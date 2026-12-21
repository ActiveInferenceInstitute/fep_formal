"""Static inventory for the deliberately small command dialect in this supplement.

Lean remains the elaborator. This lexer keeps documentation and literals out
of the graph and preserves physical line numbers. Unknown declaration forms
are errors, not an invitation to silently lower the audit count.
"""

import hashlib
import re
from dataclasses import dataclass
from pathlib import Path


def read_file(path: Path) -> bytes:
    if not path.is_file() or path.is_symlink():
        raise ValueError(f"Missing or non-regular input: {path}")
    raw = path.read_bytes()
    if not raw.strip():
        raise ValueError(f"Empty input: {path}")
    return raw


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def mask_lean(text: str) -> str:
    """Blank nested Lean comments and literals without joining adjacent tokens."""
    chars = list(text)
    i = depth = 0
    while i < len(text):
        start = i
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            if not depth:
                raise ValueError("Unmatched Lean block comment closer")
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i == -1:
                i = len(text)
        elif text[i] == '"' or text[i] == "«":
            close = '"' if text[i] == '"' else "»"
            i += 1
            while i < len(text) and text[i] != close:
                i += 2 if text[i] == "\\" and close == '"' else 1
            if i >= len(text):
                raise ValueError("Unclosed Lean literal")
            i += 1
        elif text[i] == "r" and (raw := re.compile('r(#*)"').match(text, i)):
            close = '"' + raw[1]
            end = text.find(close, raw.end())
            if end < 0:
                raise ValueError("Unclosed Lean raw string")
            i = end + len(close)
        elif text[i] == "'" and (lit := re.compile(r"'(?:\\.|[^'\n])'").match(text, i)):
            i = lit.end()
        else:
            i += 1
            continue
        for index in range(start, i):
            if chars[index] != "\n":
                chars[index] = " "
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(chars)


NAME = r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*"
IMPORT = re.compile(rf"(?:(?:public|meta)\s+)*import\s+({NAME})")
DECL = re.compile(
    rf"(?:@\[[^\]]+\]\s*)*(?:(private|public|protected)\s+)?"
    rf"(?:theorem|lemma)\s+({NAME})(?=\s|:|\(|\[|\{{|$)"
)
SCOPE = re.compile(rf"(namespace|(?:noncomputable )?section|end)(?:\s+({NAME}))?")
PRINT = re.compile(rf"#print\s+axioms\s+({NAME})")


@dataclass(frozen=True)
class Source:
    name: str
    sha256: str
    imports: tuple[str, ...]
    declarations: dict[str, int]
    reports: tuple[str, ...]


def parse(name: str, data: bytes) -> Source:
    imports, reports, declarations, scopes = [], [], {}, []
    header = True
    pending_decl = None
    text = mask_lean(data.decode("utf-8").replace("\r\n", "\n"))
    for line, raw in enumerate(text.split("\n"), start=1):
        code = raw.strip()
        if not code:
            continue
        error = f"{name}.lean:{line}"
        if pending_decl and code[0] not in "([{⦃:":
            raise ValueError(f"{pending_decl}: missing theorem signature")
        pending_decl = None
        if re.search(r"\b(?:sorry|admit|axiom)\b", code):
            raise ValueError(f"{error}: unsupported proof command")
        if match := IMPORT.fullmatch(code):
            if not header or match[1] in imports:
                raise ValueError(f"{error}: misplaced or duplicate import")
            imports.append(match[1])
            continue
        if code == "module" and header and not imports:
            continue
        header = False
        if match := SCOPE.fullmatch(code):
            cmd, label = match.groups()
            if cmd == "end":
                if not scopes or label and scopes[-1][1] != label:
                    raise ValueError(f"{error}: unmatched end")
                scopes.pop()
            else:
                if cmd == "namespace" and not label:
                    raise ValueError(f"{error}: empty namespace")
                scopes.append((cmd, label))
        elif match := DECL.match(code):
            tail = code[match.end() :].lstrip()
            if not tail:
                pending_decl = error
            elif tail[0] not in "([{⦃:" or re.search(
                r"\b(?:theorem|lemma|import|namespace|section|end)\b|#print", tail
            ):
                raise ValueError(f"{error}: malformed declaration")
            if match[1] == "private":
                continue
            ns = [s for k, s in scopes if k == "namespace"]
            full = ".".join([*ns, match[2]])
            if full in declarations:
                raise ValueError(f"{error}: duplicate theorem {full}")
            declarations[full] = line
        elif match := PRINT.fullmatch(code):
            reports.append(match[1])
        elif code.startswith("#") or re.search(
            r"\b(?:import|theorem|lemma|namespace|section|end)\b|#print",
            code,
        ):
            raise ValueError(f"{error}: unsupported or malformed command {code!r}")
    if pending_decl:
        raise ValueError(f"{pending_decl}: missing theorem signature")
    if scopes:
        raise ValueError(f"{name}.lean: unclosed section or namespace {scopes[-1]}")
    return Source(name, digest(data), tuple(imports), declarations, tuple(reports))


def external_imports(data: bytes) -> list[str]:
    """Read the import header of a maintained Lake module for source binding."""
    imports = []
    for raw in mask_lean(data.decode()).splitlines():
        line = raw.strip()
        if not line or line in ("module", "prelude"):
            continue
        if match := IMPORT.fullmatch(line):
            imports.append(match[1])
        elif re.search(r"\bimport\b", line):
            raise ValueError(f"Unsupported Lake import: {line!r}")
        else:
            break
    return imports
