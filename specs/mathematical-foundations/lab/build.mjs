// Build the offline reader from the same pure modules used in the tests.
import {readFileSync, writeFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {join, dirname} from "node:path";
import * as model from "./model.mjs";
import * as figures from "./figures.mjs";
import {lessons} from "./lessons.mjs";
import {results} from "./reader.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const read = name => readFileSync(join(here, name), "utf8");
const pages = lessons(model, figures);
const number = i => String(i + 1).padStart(2, "0");
const repo = "https://github.com/ActiveInferenceInstitute/fep_formal/blob/main/";
const guide = repo + "specs/mathematical-foundations/README.md";

function links([path, ...names]) {
  const source = read("../../../" + path).split("\n");
  return names.map(name => {
    const matches = source.flatMap((s, i) => s.trim().split(/\s+/).slice(0, 2).join(" ") === "theorem " + name ? [i+1] : []);
    if (matches.length !== 1) throw Error("Expected a unique theorem in " + path + " for " + name);
    return `<a href="${repo}${path}#L${matches[0]}">${name}</a>`;
  }).join(" ");
}

function article(page, i) {
  const inputs = page.controls.map((c, j) => {
    const id = page.id + "-" + j;
    const field = c.options ?
      `<select id="${id}">${c.options.map((o, k) => `<option value="${k}"${k === c.value ? " selected" : ""}>${o}</option>`).join("")}</select>` :
      `<input id="${id}" type="range" min="${c.min}" max="${c.max}" value="${c.value}">`;
    return `<div><label for="${id}">${c.label}</label><output for="${id}">${c.options ? c.options[c.value] : c.show(c.value)}</output>${field}</div>`;
  }).join("");
  return `<article id="${page.id}" aria-labelledby="title-${i}">
    <header><span>${number(i)} / ${page.label}</span><span>${page.chapter}</span></header>
    <h2 id="title-${i}">${page.question}</h2>
    <p class="lead">${page.lead}</p>
    <div class="controls">${inputs}<button aria-label="Reset ${page.label.toLowerCase()}">Reset</button></div>
    <div class="results" aria-live="polite" aria-atomic="true">${results(page.view(page.controls.map(c => c.value)))}</div>
    <div class="rule">${page.rule}</div>
    <div class="notes"><div><h3>Derivation</h3><p>${page.why}</p></div><div><h3>Try this</h3><p>${page.try}</p></div></div>
    <div class="check"><h3>Check by hand</h3><p>${page.check}</p>${page.sourceTable || ""}</div>
    <footer>Lean sources ${page.owners.map(links).join(" ")}</footer>
    <aside>FEP_Formal &nbsp; / &nbsp; Information, decisions and paths <span>Finite examples &nbsp; · &nbsp; ${number(i)} / ${number(pages.length - 1)}</span></aside>
  </article>`;
}

// Inline the import-free modules once. No local fetch, server, CDN or library at runtime.
const inline = ["model", "figures", "lessons", "reader"].map(s => read(s + ".mjs")).join("\n");
const namespace = lib => "{" + Object.keys(lib).join(",") + "}";
const html = `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Information, decisions and paths · FEP_Formal</title>
<style>${read("reader.css")}</style>
</head>
<body>
<div class="intro">
  <div class="brand">FEP_Formal &nbsp; / &nbsp; Mathematical methods</div>
  <h1>Information, decisions and paths</h1>
  <p>Six finite experiments. Change the settings, compare the cases, then follow the link to the corresponding Lean statement. Values are calculated locally and rounded for display. Each theorem has its own hypotheses.</p>
  <noscript>Enable JavaScript to change the settings. The figures below show the worked examples.</noscript>
</div>
<nav aria-label="Experiments">${pages.map((p,i) => `<a href="#${p.id}">${number(i)} ${p.label}</a>`).join("")}
<a href="${guide}">Proof guide ↗</a><button id="print">Print</button></nav>
<main>${pages.map(article).join("\n")}</main>
<script type="module">
${inline}
activate(lessons(${namespace(model)}, ${namespace(figures)}));
</script>
</body>
</html>
`;
const files = { "finite-lab.html": html, "information.svg": pages[0].view([4, 3]).figure + "\n" };
const args = process.argv.slice(2);
if (args.length > 1 || (args.length === 1 && args[0] !== "--check")) throw Error("Usage: node lab/build.mjs [--check]");
for (const [name, data] of Object.entries(files)) {
  const path = join(here, "..", name);
  if (args.length) {
    if (readFileSync(path, "utf8") !== data) throw Error("Stale output: " + name);
  } else writeFileSync(path, data);
  console.log((args.length ? "Checked " : "Built ") + name);
}
