// Source browser. Display source text through textContent, never as markup.
export function library(host, data, navigate, copy) {
  const { inventory, sources } = data;
  const modules = new Map(inventory.modules.map((m) => [m.name, m]));
  const names = new Map(inventory.theorems.map((t) => [t.name, t]));
  const el = (id) => host.querySelector("#" + id);
  const node = (tag, value) => {
    const x = document.createElement(tag);
    x.textContent = value;
    return x;
  };
  const picker = el("declarations");
  const search = el("search");
  const filter = el("filter");
  const title = el("declaration");
  const excerpt = el("excerpt");
  const command = el("proof-command");
  const relationships = el("dependencies");
  function block(row) {
    const lines = sources[row.module].split("\n");
    const start = row.line - 1;
    const next = lines.findIndex(
      (text, i) =>
        i > start &&
        /^(?:(?:private |protected )?(?:theorem|lemma|def|abbrev|structure|inductive|example|instance) |namespace |end\b|#print |\/--)/.test(
          text,
        ),
    );
    return lines
      .slice(start, next < 0 ? lines.length : next)
      .join("\n")
      .trimEnd();
  }
  const listing = inventory.theorems.map((item) => {
    const context = block(item).split(/:=\s*by\b/)[0];
    return { ...item, haystack: [item.name, item.file, context].join(" ").toLowerCase() };
  });
  for (const id of inventory.groups) filter.add(new Option(id[0].toUpperCase() + id.slice(1), id));
  let current = "";
  function options(missing = false) {
    const tokens = search.value.toLowerCase().trim().split(/\s+/);
    const visible =
      missing === true
        ? []
        : listing.filter(
            (i) =>
              (!filter.value || i.groups.includes(filter.value)) &&
              tokens.every((t) => i.haystack.includes(t)),
          );
    el("count").textContent = visible.length + " of " + listing.length + " declarations";
    picker.replaceChildren(...visible.map((t) => new Option(t.name, t.name)));
    const match = visible.find((t) => t.name === current) ?? visible[0];
    picker.disabled = !match;
    el("source-record").hidden = !match;
    el("no-results").hidden = Boolean(match);
    el("no-results").textContent =
      missing === true
        ? "This declaration is unavailable in this edition. Clear the search to browse the index."
        : "No matching declarations. Clear a filter or try a shorter name.";
    if (match) show(match.name);
  }

  function moduleLink(name) {
    const nearby = inventory.theorems.find((row) => row.module === name);
    if (!nearby) return node("code", name);
    const button = node("button", name);
    button.className = "module-link";
    button.addEventListener("click", () => navigate(nearby.name));
    return button;
  }
  function show(name) {
    current = name;
    picker.value = name;
    const row = names.get(name),
      mod = modules.get(row.module);
    title.textContent = name;
    el("location").textContent = row.file + " · line " + row.line;
    el("source-digest").textContent = mod.sha256;
    excerpt.textContent = block(row);
    excerpt.scrollTop = 0;
    excerpt.scrollLeft = 0;
    el("full-module").textContent = sources[row.module];
    el("whole").open = false;
    const group = row.groups.includes(filter.value) ? filter.value : row.groups[0];
    command.textContent =
      "bash specs/mathematical-foundations/verify_decision_policy.sh --group " + group;
    const users = inventory.modules
      .filter((m) => m.imports.includes(row.module))
      .map((m) => m.name);
    relationships.replaceChildren();
    for (const [label, list] of [
      ["Imports", mod.imports],
      ["Imported by", users],
    ]) {
      const box = node("div", "");
      box.append(node("h4", label), ...list.map(moduleLink));
      if (!list.length) box.append(node("span", "None in this replay"));
      relationships.append(box);
    }
    el("group-list").textContent = row.groups.join(" · ");
    el("copy-proof").onclick = () => copy(command.textContent);
    el("copy-name").onclick = () => copy(current);
    el("source-link").href =
      "https://github.com/ActiveInferenceInstitute/fep_formal/blob/main/specs/mathematical-foundations/" +
      mod.file +
      "#L" +
      row.line;
    const url = "#library?name=" + encodeURIComponent(current);
    if (location.hash.startsWith("#library") && location.hash !== url)
      history.replaceState(null, "", url);
  }
  picker.addEventListener("change", () => show(picker.value));
  search.addEventListener("input", options);
  filter.addEventListener("change", options);
  function open(name) {
    search.value = "";
    filter.value = "";
    current = name ?? listing[0].name;
    if (!names.has(current)) search.value = current;
    options(!names.has(current));
  }
  el("clear-filter").addEventListener("click", () => open(names.has(current) ? current : null));
  return open;
}
