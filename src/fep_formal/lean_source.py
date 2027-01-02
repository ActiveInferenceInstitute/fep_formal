"""Conservative Lean source-text normalization for structural validators."""

from __future__ import annotations

import re
from collections.abc import Iterable, Iterator, Mapping, Sequence
from dataclasses import dataclass
from functools import lru_cache
from graphlib import CycleError, TopologicalSorter
from pathlib import Path
from types import MappingProxyType

_LEAN_QUALIFIED_NAME = r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*"
_LEAN_NAMESPACE_RE = re.compile(rf"^\s*namespace\s+({_LEAN_QUALIFIED_NAME})\s*$")
_LEAN_SECTION_RE = re.compile(
    rf"^\s*(?:noncomputable\s+)?section(?:\s+({_LEAN_QUALIFIED_NAME}))?\s*$"
)
_LEAN_END_RE = re.compile(rf"^\s*end(?:\s+({_LEAN_QUALIFIED_NAME}))?\s*$")

# Canonical theorem/lemma header regex for every catalogue/registry/coverage
# consumer. Identifiers start with a letter (Lean's own rule for the names
# these bodies use); one definition, imported everywhere a theorem roster is
# parsed.
LEAN_ATTRIBUTE_PREFIX = r"(?:@\[[^\]\r\n]*\][ \t]*)*"
LEAN_THEOREM_RE = re.compile(
    rf"^\s*{LEAN_ATTRIBUTE_PREFIX}(?:public\s+)?(?:theorem|lemma)\s+([A-Za-z][A-Za-z0-9_]*)(?=$|\s|[:({{\[])",
    re.MULTILINE,
)
# Headers in the maintained sources have one simple module name per line.
# Lean allows separate "public import X" and "import all X" commands. Only
# the second grants the importing module access to X's private declarations.
_LEAN_IMPORT_START = r"^[ \t]*(?P<public>public[ \t]+)?(?P<meta>meta[ \t]+)?import"
_LEAN_IMPORT_COMMAND_RE = re.compile(_LEAN_IMPORT_START + r"(?=[ \t]|$)")
# Keep the two public and meta capture groups of the exported pattern.
# Horizontal whitespace prevents a missing target from swallowing a command.
LEAN_IMPORT_RE = re.compile(
    rf"{_LEAN_IMPORT_START}[ \t]+"
    # The conditional forbids "all" when the "public" group participated.
    r"(?(public)(?!all[ \t]+))(?:all[ \t]+)?"
    rf"(?!all[ \t]*\r?$){_LEAN_QUALIFIED_NAME}[ \t]*\r?$",
    re.MULTILINE,
)
# Conversion also accepts Unicode and quoted identifiers from user sketches.
_LEAN_IMPORT_PREFIX_RE = re.compile(
    _LEAN_IMPORT_START + r"[ \t]+(?P<all>all[ \t]+)?(?=[^ \t\r\n])"
)

# Lean 4.37.1, Init/Meta/Defs.lean (isIdFirst and isIdRest). In particular
# primes, ! and ? can occur anywhere after the first character of a name.
_ID_FIRST = (
    r"A-Za-z_\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
    r"\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9\u03b1-\u03ba\u03bc-\u03fb"
    r"\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
)
_ID_REST = _ID_FIRST + r"0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
_ID_PART = rf"(?:[{_ID_FIRST}][{_ID_REST}]*|«[^»]*»)"
_IDENTIFIER = re.compile(rf"{_ID_PART}(?:\.{_ID_PART})*")
# Lean.Parser.fieldIdxFn accepts a positive decimal index with no leading zero.
_FIELD_INDEX = re.compile(r"[1-9][0-9]*")
_CHAR_LITERAL = re.compile(
    r"'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|u\{[\da-fA-F]+\}|.)|[^'\\\n])'"
)
_COMMENT_START = re.compile(r"--[^\n]*|/-")
_LEAN_TOKEN = re.compile(
    rf'{_COMMENT_START.pattern}|r#*"|{_CHAR_LITERAL.pattern}'
    rf"|`?{_IDENTIFIER.pattern}|{_FIELD_INDEX.pattern}|\S"
)
_COMMENT_DELIMITER = re.compile(r"/-|-/")
_STRING_DELIMITER = re.compile(r'\\[\s\S]|["{]')

# Lean 4.37.1 uses interpolatedStr(term) either immediately or after a
# reference, a diagnostic name, or a bracketed trace category. Match whole
# tokens only. Qualified names, quoted identifiers and Name literals differ.
_INTERPOLATORS = frozenset(
    {
        "s!",
        "f!",
        "m!",
        "println!",
        "dbg_trace",
        "throwError",
        "reportIssue!",
        "reportDbgIssue!",
        "reportEMatchIssue!",
    }
)
_NAMED_DIAGNOSTICS = frozenset({"throwNamedError", "logNamedError", "logNamedWarning"})
_NAMED_AT = frozenset(name + "At" for name in _NAMED_DIAGNOSTICS)
_TRACE_HEADS = frozenset({"trace", "Macro.trace", "trace_goal"})
_GROUPS = {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}
# These markers cannot occur as single source tokens.
_GROUPED_TERM = "(term)"
_PENDING_PROJECTION = "(term)."
_TRACE_MESSAGE = "trace[category]"


def _is_reference(token: str) -> bool:
    return token == _GROUPED_TERM or _IDENTIFIER.fullmatch(token) is not None


def _interpolates(recent: list[str], *, adjacent: bool) -> bool:
    """Recognize only the message argument of a pinned interpolation form."""
    if not recent:
        return False
    last = recent[-1]
    if last in _INTERPOLATORS or last == _TRACE_MESSAGE:
        return True
    if last == "v!" and adjacent:  # Lake's version literal requires noWs
        return True
    if len(recent) < 2:
        return False
    if recent[-2] == "throwErrorAt":
        return _is_reference(last)
    if not _IDENTIFIER.fullmatch(last):
        return False
    return recent[-2] in _NAMED_DIAGNOSTICS or (
        len(recent) == 3 and recent[0] in _NAMED_AT and _is_reference(recent[1])
    )


class _StringContext:
    """Keep the last three arguments at the current delimiter depth."""

    def __init__(self) -> None:
        self.recent: list[str] = []
        self.groups: list[tuple[str, str, list[str]]] = []

    def record(self, token: str, *, adjacent: bool) -> None:
        if token in _GROUPS:
            kind = "group"
            if token == "[" and adjacent and self.recent:
                # The opening bracket is part of the trace keyword. A space
                # before it denotes a separate argument, as in trace [xs].
                if self.recent[-1] in _TRACE_HEADS:
                    kind = "trace"
                elif _is_reference(self.recent[-1]):
                    kind = "index"
            self.groups.append((_GROUPS[token], kind, self.recent))
            self.recent = []
            return
        if self.groups and token == self.groups[-1][0]:
            _, kind, outer = self.groups.pop()
            if (
                kind == "trace"
                and len(self.recent) == 1
                and _IDENTIFIER.fullmatch(self.recent[0])
            ):
                token = _TRACE_MESSAGE
            else:
                token = _GROUPED_TERM
            if kind in {"trace", "index"}:
                outer.pop()
            self.recent = outer
        elif adjacent and self.recent:
            # A leading dot in the reference slot introduces a constructor
            # such as .missing. Only the identifier must touch the dot.
            if (
                len(self.recent) >= 2
                and self.recent[-1] == "."
                and (self.recent[-2] == "throwErrorAt" or self.recent[-2] in _NAMED_AT)
                and _IDENTIFIER.fullmatch(token)
            ):
                self.recent[-1] = _GROUPED_TERM
                return
            # Keep refs.2.1 and refs[i]!.raw in one argument slot. Lean's
            # projection parser requires adjacency on both sides of the dot.
            if self.recent[-1] == _GROUPED_TERM and token in {"!", "?"}:
                return
            if token == "." and _is_reference(self.recent[-1]):
                self.recent[-1] = _PENDING_PROJECTION
                return
            if self.recent[-1] == _PENDING_PROJECTION and (
                _IDENTIFIER.fullmatch(token) or _FIELD_INDEX.fullmatch(token)
            ):
                self.recent[-1] = _GROUPED_TERM
                return
        self.recent.append(token)
        if len(self.recent) > 3:
            self.recent.pop(0)


def _block_comment_end(source: str, start: int) -> int | None:
    depth = 1
    for delimiter in _COMMENT_DELIMITER.finditer(source, start):
        depth += 1 if delimiter[0] == "/-" else -1
        if not depth:
            return delimiter.end()
    return None


def _string_chunk(source: str, start: int, *, interpolated: bool) -> tuple[int, bool]:
    """Find the closing quote or the next unescaped interpolation opener."""
    for delimiter in _STRING_DELIMITER.finditer(source, start):
        if delimiter[0] == '"':
            return delimiter.end(), False
        if interpolated and delimiter[0] == "{":
            return delimiter.end(), True
    return len(source), False


def _lean_source_mask(
    source: str, *, expose_interpolations: bool = False
) -> tuple[str, list[tuple[int, int | None]]]:
    """Mask literals and comments, optionally keeping executable string terms."""
    # Ordinary Lean identifiers (including primes) cannot hide a comment
    # opener. Only skip tokenization when there is no possible literal or
    # quoted identifier. Both paths consume nested comments identically.
    has_strings = '"' in source
    tokens = _LEAN_TOKEN
    if not has_strings and "«" not in source and not _CHAR_LITERAL.search(source):
        if "--" not in source and "/-" not in source:
            return source, []
        tokens = _COMMENT_START
    output: list[str] = []
    block_comments: list[tuple[int, int | None]] = []
    context = _StringContext()
    # Track the delimiter depth at each interpolation opener. Ordinary braces
    # in a term (e.g. structure literals) must not resume the enclosing string.
    interpolations: list[int] = []
    outer_start = copied = pos = previous_end = 0
    while match := tokens.search(source, pos):
        token = match[0]
        start, pos = match.span()
        adjacent = start == previous_end
        if token == "/-":
            stop = _block_comment_end(source, pos)
            if not interpolations:
                block_comments.append((start, stop))
            pos = len(source) if stop is None else stop
        elif token.startswith("--"):
            pass  # The token already covers the whole line comment.
        elif token.startswith("r") and token.endswith('"'):
            # Lean.Parser.rawStrLitFnAux permits zero or more hashes. Quotes
            # followed by too few hashes and backslashes are ordinary text.
            closing = '"' + token[1:-1]
            end = source.find(closing, pos)
            pos = len(source) if end < 0 else end + len(closing)
            context.recent.clear()
        elif token == '"' or (
            token == "}"
            and interpolations
            and len(context.groups) == interpolations[-1]
        ):
            if token == "}":
                interpolations.pop()
                interpolated = True
            else:
                if not interpolations:
                    outer_start = start
                interpolated = _interpolates(context.recent, adjacent=adjacent)
            context.recent.clear()
            pos, opens_term = _string_chunk(source, pos, interpolated=interpolated)
            if opens_term:
                interpolations.append(len(context.groups))
            if not expose_interpolations:
                start = outer_start
        elif token.startswith("'") and len(token) > 1:
            context.recent.clear()
        else:
            if has_strings:
                context.record(token, adjacent=adjacent)
            previous_end = pos
            continue
        if not interpolations or expose_interpolations:
            output.append(source[copied:start])
            output.append(_blank(source[start:pos]))
            copied = pos
    if interpolations and not expose_interpolations:
        output.append(source[copied:outer_start])
        output.append(_blank(source[outer_start:]))
    else:
        output.append(source[copied:])
    return "".join(output), block_comments


def _blank(text: str) -> str:
    """Blank whole runs without changing offsets, including CR before LF."""
    if "\n" not in text:
        return " " * len(text)
    return re.sub(r"[^\n]+", lambda run: " " * len(run[0]), text)


def _lean_proof_tokens(source: str) -> Iterator[str]:
    """Keep complete identifiers, including quoted names and primes."""
    masked, _ = _lean_source_mask(source, expose_interpolations=True)
    return (token[0] for token in _LEAN_TOKEN.finditer(masked))


# Content identity, never filesystem identity. Bound both entry count and each
# retained source length; cache only the immutable mask, not comment boundaries.
_MASK_CACHE_MAX_ENTRIES = 32
# Cover large maintained modules without admitting unbounded cache entries.
_MASK_CACHE_MAX_SOURCE_CHARS = 262_144


@lru_cache(maxsize=_MASK_CACHE_MAX_ENTRIES)
def _cached_lean_code_without_comments(source: str) -> str:
    return _lean_source_mask(source)[0]


def lean_code_without_comments(source: str) -> str:
    """Blank nested comments and strings while preserving source offsets.

    Lean permits nested block comments.  Regex-based structural checks must not
    accept declarations or dependencies that occur only in comments or string
    literals, while source-block extraction still needs exact byte offsets.
    Every removed non-newline character is therefore replaced with one space.
    """
    if type(source) is str and len(source) <= _MASK_CACHE_MAX_SOURCE_CHARS:
        return _cached_lean_code_without_comments(source)
    return _lean_source_mask(source)[0]


def lean_import_modules(source: str, *, strict: bool = False) -> tuple[str, ...]:
    """Return distinct direct dependencies in first-use order for canonical Lean.

    Each target contributes one graph edge even if imported at several
    visibilities. Hoisting uses the original commands to retain those modes.
    Reject unsupported import lines so they cannot silently drop a dependency.
    Native audits also reject an import token outside a canonical command,
    such as a second command on the module header line.
    """
    targets: dict[str, None] = {}
    for number, line in enumerate(lean_code_without_comments(source).splitlines(), 1):
        if "import" not in line:
            continue
        if _LEAN_IMPORT_COMMAND_RE.match(line) is None and (
            not strict or re.search(r"\bimport\b", line) is None
        ):
            continue
        match = LEAN_IMPORT_RE.fullmatch(line)
        if match is None:
            raise ValueError(
                f"unsupported Lean import at line {number}: {line.strip()}"
            )
        targets[line.split()[-1]] = None
    return tuple(targets)


def is_lean_qualified_name(value: str) -> bool:
    """Return whether ``value`` is a simple or dot-qualified Lean name."""
    return re.fullmatch(_LEAN_QUALIFIED_NAME, value) is not None


def lean_module_source(source: str) -> str:
    """Preserve a module-less source's public surface under Lean's module system.

    Only command lines outside comments and strings are rewritten. Existing
    modules retain their declared visibility; theorem statements and proofs are
    left byte-for-byte intact.
    """
    code, block_comments = _lean_source_mask(source)
    if re.match(r"\s*module(?:\s|$)", code):
        return source
    lines = source.splitlines(keepends=True)
    commands = code.splitlines(keepends=True)
    imports = [
        (index, match)
        for index, line in enumerate(commands)
        if (match := _LEAN_IMPORT_PREFIX_RE.match(line)) is not None
    ]
    end = imports[-1][0] + 1 if imports else 0
    insertion = sum(len(line) for line in lines[:end])
    for start, stop in block_comments:
        if start < insertion and (stop is None or insertion < stop):
            if stop is None:
                # Preserve malformed input for Lean to reject; never hide the
                # visibility marker inside an unterminated trailing comment.
                return source
            insertion = stop
            break
    promoted = 0
    for index, match in imports:
        # Lean forbids re-exporting private declarations with public import all.
        if match.group("public") is None and match.group("all") is None:
            offset = (
                match.start("meta")
                if match.group("meta") is not None
                else commands[index].index("import")
            )
            lines[index] = lines[index][:offset] + "public " + lines[index][offset:]
            promoted += 1
    insertion += len("public ") * promoted
    converted = "".join(lines)
    section = "\n@[expose] public section\n"
    if insertion and converted[insertion - 1] != "\n":
        section = "\n" + section
    return "module\n" + converted[:insertion] + section + converted[insertion:]


def iter_lean_namespace_scopes(
    source: str,
) -> Iterator[tuple[str, tuple[str, ...], str | None]]:
    """Yield comment-free lines with their active and newly opened namespaces."""
    blocks: list[tuple[str, str | None]] = []
    for line in lean_code_without_comments(source).splitlines():
        opened_namespace: str | None = None
        if match := _LEAN_NAMESPACE_RE.match(line):
            opened_namespace = match.group(1)
            blocks.append(("namespace", opened_namespace))
        elif match := _LEAN_SECTION_RE.match(line):
            blocks.append(("section", match.group(1)))
        elif match := _LEAN_END_RE.match(line):
            name = match.group(1)
            if name is None:
                if blocks:
                    blocks.pop()
            else:
                for index in range(len(blocks) - 1, -1, -1):
                    block_name = blocks[index][1]
                    if block_name == name or (
                        block_name is not None and block_name.rsplit(".", 1)[-1] == name
                    ):
                        del blocks[index:]
                        break
        namespaces = tuple(
            name for kind, name in blocks if kind == "namespace" and name is not None
        )
        yield line, namespaces, opened_namespace


def lean_outer_namespaces(source: str) -> tuple[str, ...]:
    """Return every namespace opened outside another namespace block."""
    return tuple(
        opened_namespace
        for _line, namespaces, opened_namespace in iter_lean_namespace_scopes(source)
        if opened_namespace is not None and len(namespaces) == 1
    )


def lean_declaration_conclusion(source: str) -> str:
    """Return the complete supported theorem/lemma result before its proof."""
    match = LEAN_THEOREM_RE.search(lean_code_without_comments(source))
    if match is None:
        raise ValueError("Lean declaration has no theorem or lemma header")
    colon, proof = lean_theorem_header_delimiters(source, match.end())
    conclusion = lean_code_without_comments(source)[colon + 1 : proof].strip()
    if not conclusion:
        raise ValueError("Lean declaration conclusion is empty")
    return conclusion


__all__ = [
    "LEAN_ATTRIBUTE_PREFIX",
    "LEAN_IMPORT_RE",
    "LEAN_THEOREM_RE",
    "is_lean_qualified_name",
    "iter_lean_namespace_scopes",
    "lean_code_without_comments",
    "lean_declaration_conclusion",
    "lean_import_modules",
    "lean_outer_namespaces",
]


def lean_syntax_mask(source: str) -> str:
    """Mask comments and literals while preserving every source offset."""
    code = lean_code_without_comments(source)
    # The shared lexer already masked character literals at token boundaries.
    # Matching them again here would also erase the primes in names like x'a'.
    quoted_identifiers = re.compile(r"«[^»]*»")
    code = quoted_identifiers.sub(
        lambda match: "".join("\n" if c == "\n" else " " for c in match[0]), code
    )
    if "«" in code or "»" in code:
        raise ValueError("unsupported or unterminated Lean quoted identifier")
    return code


def lean_dependency_order(direct: Mapping[str, Sequence[str]]) -> tuple[str, ...]:
    """Order a closed adjacency map, prerequisites first, without recursion."""
    sorter: TopologicalSorter[str] = TopologicalSorter()
    for name in sorted(direct):
        dependencies = sorted(set(direct[name]))
        for dependency in dependencies:
            if dependency not in direct:
                raise ValueError(f"{name}: unknown local Lean import {dependency}")
        sorter.add(name, *dependencies)
    try:
        return tuple(sorter.static_order())
    except CycleError as error:
        # graphlib follows successor links. Display the actual import direction
        # and choose a reproducible start even when the cycle has other users.
        cycle = list(reversed(error.args[1][1:]))
        start = cycle.index(min(cycle))
        path = cycle[start:] + cycle[:start] + [cycle[start]]
        raise ValueError("cyclic formal Lean imports: " + " -> ".join(path)) from error


@dataclass(frozen=True)
class LeanImportGraph:
    """Local build dependencies only. Imports supply no scientific claims."""

    direct: Mapping[str, tuple[str, ...]]
    reverse: Mapping[str, tuple[str, ...]]
    order: tuple[str, ...]

    @classmethod
    def from_sources(
        cls,
        sources: Mapping[str, str],
        *,
        forbidden: Iterable[str] = ("FepSketches.composed", "FepSketches.fep_all"),
    ) -> LeanImportGraph:
        """Index the complete module universe or reject inconsistent inputs."""
        blocked = frozenset(forbidden)
        direct: dict[str, tuple[str, ...]] = {}
        for name in sorted(sources):
            if not name.startswith("FepSketches.") or not is_lean_qualified_name(name):
                raise ValueError(f"invalid local Lean module: {name!r}")
            try:
                imports = lean_import_modules(sources[name], strict=True)
            except ValueError as error:
                raise ValueError(f"{name}: {error}") from error
            local = tuple(
                sorted(
                    target
                    for target in imports
                    if target == "FepSketches" or target.startswith("FepSketches.")
                )
            )
            for target in local:
                if target in blocked:
                    raise ValueError(f"{name}: forbidden aggregate import {target}")
            direct[name] = local
        order = lean_dependency_order(direct)
        reverse: dict[str, list[str]] = {name: [] for name in direct}
        for name, imports in direct.items():
            for dependency in imports:
                reverse[dependency].append(name)
        return cls(
            MappingProxyType(direct),
            MappingProxyType({k: tuple(v) for k, v in reverse.items()}),
            order,
        )

    def _closure(
        self, targets: Iterable[str], edges: Mapping[str, tuple[str, ...]]
    ) -> tuple[str, ...]:
        seen = {targets} if isinstance(targets, str) else set(targets)
        unknown = sorted(name for name in seen if name not in edges)
        if unknown:
            raise ValueError("unknown Lean target: " + ", ".join(unknown))
        stack = list(seen)
        while stack:
            for name in edges[stack.pop()]:
                if name not in seen:
                    seen.add(name)
                    stack.append(name)
        return tuple(name for name in self.order if name in seen)

    def dependencies(self, targets: Iterable[str]) -> tuple[str, ...]:
        """Targets and all their transitive imports in dependency order."""
        return self._closure(targets, self.direct)

    def affected(self, targets: Iterable[str]) -> tuple[str, ...]:
        """Targets and all their transitive importers in dependency order."""
        return self._closure(targets, self.reverse)


def formal_import_graph(project_root: Path) -> LeanImportGraph:
    """Plan the canonical formal and catalogue projections entirely in memory.

    Import generators lazily because both generators depend on this lexer.
    Inventory and namespace checks use the formal manifest. Workspace copies
    may still be stale when maintainers ask what a source edit will affect.
    """
    from fep_formal.catalogue.generation import fep_all_projection_sources
    from fep_formal.formal import (
        formal_module_imports,
        formal_resource_manifest_drift,
        formal_resource_paths,
        render_formal_aggregate,
    )

    drift = formal_resource_manifest_drift(project_root)
    if drift:
        raise ValueError(
            "formal resource manifest drift: " + ", ".join(map(str, drift))
        )
    sources = {
        name: (
            render_formal_aggregate()
            if name == "FepSketches.composed"
            else path.read_text(encoding="utf-8")
        )
        for name, path in zip(
            formal_module_imports(),
            formal_resource_paths(project_root=project_root),
            strict=True,
        )
    }
    for relative, source in fep_all_projection_sources().items():
        name = "FepSketches." + ".".join(relative.with_suffix("").parts)
        if name in sources:
            raise ValueError(f"duplicate Lean module owner: {name}")
        sources[name] = source
    return LeanImportGraph.from_sources(sources)


def lean_theorem_header_delimiters(source: str, start: int) -> tuple[int, int]:
    """Locate the goal colon and proof assignment in supported source headers.

    This is a conservative lexical extractor, not Lean elaboration. Balanced
    binders and parenthesized expressions are supported. Top-level simple
    ``let``/``letI`` initializers consume their own assignment; unparenthesized
    tactic/binder constructs in such initializers are refused rather than
    returning a truncated proposition. Returned offsets address original text.
    """
    return _theorem_header_in_mask(lean_syntax_mask(source), start)


_HEADER_WORD = re.compile(r"[\w'.]+")


def _theorem_header_in_mask(code: str, start: int) -> tuple[int, int]:
    """Read one header in the shared syntax mask, preserving source offsets."""
    command = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]\r\n]*\][ \t]*)*"
        r"(?:(?:public|private|protected|noncomputable|unsafe|partial)\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|instance|opaque|inductive|class|"
        r"axiom|constant|example|namespace|section|end)\b"
    )
    declaration_line = code.rfind("\n", 0, start) + 1
    declaration_indent = len(code[declaration_line:start]) - len(
        code[declaration_line:start].lstrip()
    )
    boundaries = (
        match
        for match in command.finditer(code, start)
        if len(match[0]) - len(match[0].lstrip()) <= declaration_indent
    )
    # Only the final token before the line can be a misplaced modifier.
    # Keep one extra character for the word boundary at the longest spelling.
    previous = declaration_line
    while previous and code[previous - 1].isspace():
        previous -= 1
    before_declaration = code[max(0, previous - len("noncomputable") - 1) : previous]
    if re.search(
        r"\b(?:private|protected|noncomputable|unsafe|partial)\s*$", before_declaration
    ):
        raise ValueError("unsupported multiline Lean declaration modifier")
    boundary = next(boundaries, None)
    stop = boundary.start() if boundary else len(code)
    stack: list[str] = []
    pairs = {")": "(", "}": "{", "]": "["}
    goal: int | None = None
    pending_let = False
    saw_let_initializer = False
    saw_result_function = False
    unsupported = {
        "by",
        "do",
        "have",
        "haveI",
        "haveI'",
        "letI'",
        "suffices",
        "show",
        "match",
        "calc",
    }
    index = start
    while index < stop:
        char = code[index]
        if not stack and char == "|" and goal is not None:
            line_start = code.rfind("\n", 0, index) + 1
            line_stop = code.find("\n", index)
            line_stop = stop if line_stop < 0 else line_stop
            clause = code[index + 1 : line_stop]
            if not code[line_start:index].strip() and "=>" in clause:
                pattern = clause.split("=>", 1)[0]
                if (
                    "|" not in pattern
                    and not saw_let_initializer
                    and not pending_let
                    and not saw_result_function
                ):
                    return goal, index
        if not stack and code[index : index + 2] == ":=":
            if goal is None:
                raise ValueError("Lean theorem header has no goal colon")
            if pending_let:
                pending_let = False
                saw_let_initializer = True
                index += 2
                continue
            return goal, index
        if char in "({[":
            stack.append(char)
        elif char in ")}]":
            if not stack or stack.pop() != pairs[char]:
                raise ValueError("unbalanced Lean theorem header")
        elif char == ":" and not stack and goal is None:
            goal = index
        elif not stack and (char.isalpha() or char == "_"):
            match = _HEADER_WORD.match(code, index)
            assert match is not None
            token = match[0]
            if goal is not None:
                if token == "where":
                    return goal, index
                if token == "fun":
                    saw_result_function = True
                if token in {"let", "letI"}:
                    tail = code[index + len(token) : stop].lstrip()
                    if (
                        pending_let
                        or tail.startswith(("(", "⟨"))
                        or re.match(r"(?:rec|mut)\b", tail)
                    ):
                        raise ValueError("unsupported top-level Lean let binding")
                    pending_let = True
                elif token in unsupported:
                    raise ValueError(
                        "unsupported unparenthesized Lean result expression"
                    )
            index += len(token)
            continue
        index += 1
    raise ValueError("Lean theorem header has no supported proof delimiter")
