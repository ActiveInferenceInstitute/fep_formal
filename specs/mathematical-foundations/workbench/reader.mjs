// Navigation and events live here. Model functions never touch browser state.
export function activate(data, views, catalog) {
  const el = (id) => document.getElementById(id);
  const nav = el("chapters");
  let id, p, active;
  let timer;
  function announce(message) {
    const status = el("notice");
    status.textContent = message;
    clearTimeout(timer);
    timer = setTimeout(() => {
      status.textContent = "";
    }, 5000);
  }
  async function copy(text) {
    try {
      await navigator.clipboard.writeText(text);
      announce("Copied to the clipboard.");
    } catch {
      const value = el("manual-copy");
      value.hidden = false;
      value.value = text;
      value.focus();
      value.select();
      announce("Select and copy the highlighted text.");
    }
  }
  function inspect(name) {
    location.hash = "library?name=" + encodeURIComponent(name);
  }
  const browse = library(el("library"), data, inspect, copy);
  const settings = new Map();
  const number = (n) => n.toLocaleString("en-US", { maximumFractionDigits: 7 });
  function update(replace = true) {
    active = snapshot(catalog, id, p, data.edition);
    const study = catalog[id],
      result = active.result;
    const view = views[id](p, result);
    settings.set(id, p);
    for (const [key, c] of Object.entries(study.controls)) {
      const input = el("setting-" + key);
      input.value = p[key];
      if (!c.options) el("value-" + key).textContent = number(p[key]) + c.unit;
      if (key === "radius") input.closest("label").hidden = p.shape !== "square";
    }
    el("figure-title").textContent = view.heading;
    el("figure").innerHTML = view.figure;
    el("message").textContent = view.result;
    el("facts").innerHTML = view.facts;
    el("calculation").innerHTML = view.details;
    el("inspect").textContent = active.theorem;
    if (replace) history.replaceState(null, "", "#" + id + "?" + new URLSearchParams(p));
    el("guide").href =
      "https://github.com/ActiveInferenceInstitute/fep_formal/blob/main/specs/mathematical-foundations/" +
      study.guide;
    el("to-resolution").hidden = id !== "observations";
    const useFirst = el("use-first");
    useFirst.hidden = id !== "resolution" || result.first === null || p.level === result.first;
    useFirst.onclick = () => {
      p = parameters(study, { ...p, level: result.first });
      update();
    };
  }
  function chapter(key, query) {
    const study = catalog[key];
    const incoming = {};
    try {
      for (const [k, v] of query) {
        if (!Object.hasOwn(study.controls, k) || Object.hasOwn(incoming, k) || !v.trim())
          throw Error();
        incoming[k] = study.controls[k].options ? v : Number(v);
      }
      p = parameters(study, query.size ? incoming : settings.get(key));
    } catch {
      p = parameters(study);
      announce("The link contained invalid settings. Defaults restored.");
    }
    id = key;
    el("experiment").dataset.topic = id;
    el("topic").textContent = study.title;
    el("description").textContent = study.subtitle;
    el("eyebrow").textContent =
      "Experiment 0" +
      (Object.keys(catalog).indexOf(id) + 1) +
      " / 0" +
      Object.keys(catalog).length;
    el("limits").textContent = study.scope;
    el("assumption").textContent = study.assumption;
    el("derivation").textContent = study.derivation;
    el("calculation-panel").open = false;
    const controls = el("controls");
    controls.replaceChildren();
    for (const [k, c] of Object.entries(study.controls)) {
      const label = document.createElement("label");
      const name = document.createElement("span");
      name.textContent = c.label;
      const input = document.createElement(c.options ? "select" : "input");
      input.id = "setting-" + k;
      label.htmlFor = input.id;
      label.append(name, input);
      if (c.options) {
        for (const [value, text] of Object.entries(c.options)) input.add(new Option(text, value));
      } else {
        Object.assign(input, { type: "range", min: c.min, max: c.max, step: c.step });
        const output = document.createElement("output");
        output.id = "value-" + k;
        output.htmlFor.add(input.id);
        name.append(output);
      }
      controls.append(label);
      input.addEventListener("input", () => {
        p = { ...p, [k]: c.options ? input.value : input.valueAsNumber };
        update();
      });
    }
    const presets = el("presets");
    presets.replaceChildren();
    for (const [title, changes] of Object.entries(study.presets)) {
      const button = document.createElement("button");
      button.textContent = title;
      button.addEventListener("click", () => {
        p = parameters(study, changes);
        update();
      });
      presets.append(button);
    }
    update();
  }
  function route() {
    const [requested, raw = ""] = location.hash.slice(1).split("?");
    const query = new URLSearchParams(raw);
    const inLibrary = requested === "library";
    const key = Object.hasOwn(catalog, requested) ? requested : "observations";
    for (const a of nav.querySelectorAll("a")) {
      if (a.hash === "#" + (inLibrary ? "library" : key)) a.setAttribute("aria-current", "page");
      else a.removeAttribute("aria-current");
    }
    el("library").hidden = !inLibrary;
    el("experiment").hidden = inLibrary;
    el("export").hidden = inLibrary;
    el("manual-copy").hidden = true;
    if (inLibrary) {
      el("back").href = "#" + (id ?? "observations");
      browse(query.get("name"));
    } else chapter(key, query);
    document.title = (inLibrary ? "Proof index" : catalog[key].tab) + " · FEP_Formal";
    window.scrollTo(0, 0);
  }
  el("figure").onclick = (event) => {
    const button = event.target.closest("button[data-budget]");
    if (id !== "design" || !button) return;
    p = parameters(catalog[id], { ...p, budget: Number(button.dataset.budget) });
    update();
    el("figure").querySelector("[aria-pressed=true]").focus({ preventScroll: true });
  };
  el("reset").onclick = () => {
    p = parameters(catalog[id]);
    update();
  };
  el("to-resolution").onclick = () => {
    location.hash = "resolution?" + new URLSearchParams({ level: p.level, precision: p.precision });
  };
  el("inspect").onclick = () => inspect(active.theorem);
  el("copy-settings").onclick = () => copy(location.hash);
  el("print").onclick = () => window.print();
  el("load").onclick = () => el("case-file").click();
  el("case-file").onchange = async (event) => {
    const input = event.target;
    const file = input.files[0];
    input.value = "";
    if (!file) return;
    try {
      if (file.size > 100000) throw Error("Unexpected case size");
      const result = checkCase(catalog, JSON.parse(await file.text()), data.edition);
      location.hash = result.experiment + "?" + new URLSearchParams(result.parameters);
      announce("Recomputed and opened the saved example.");
    } catch {
      announce("Cannot open this case. Check its edition, settings and saved result.");
    }
  };
  el("export").onclick = () => {
    const a = document.createElement("a");
    const blob = new Blob([JSON.stringify(active, null, 2) + "\n"], { type: "application/json" });
    a.download = "fep-" + id + ".json";
    a.href = URL.createObjectURL(blob);
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 10000);
    announce("Saved the settings and numerical result.");
  };
  document.querySelector(".skip").onclick = (event) => {
    event.preventDefault();
    el("content").focus();
    el("content").scrollIntoView();
  };
  window.addEventListener("hashchange", route);
  route();
}
