import { writeFileSync } from "node:fs";
import { join } from "node:path";
import { base, here, inputs, read } from "./source.mjs";
import * as model from "./model.mjs";
import { studies, parameters, theoremFor } from "./study.mjs";

const args = process.argv.slice(2);
if (args.length && (args.length !== 1 || args[0] !== "--check"))
  throw Error("Usage: node workbench/build.mjs [--check]");
const data = inputs();
const catalog = studies(model, data.tables);
const names = new Set(data.inventory.theorems.map((t) => t.name));
const nav = Object.entries(catalog)
  .map(([id, study], i) => {
    const cases = Object.values(study.presets);
    for (const example of Object.keys(study.controls.example?.options ?? {})) {
      if (!data.tables[example]) throw Error("Missing example " + example);
      cases.push({ example });
    }
    for (const changes of cases) {
      const theorem = theoremFor(study, parameters(study, changes));
      if (!names.has(theorem)) throw Error("Missing declaration " + theorem);
    }
    return `<a href="#${id}"><small>0${i + 1}</small>${study.tab}</a>`;
  })
  .join("");
// Every browser module is import-free. Test exactly the same functions under
// Node, then combine them into one inline ES module for file:// use.
const modules = ["model", "study", "figures", "library", "reader"].map((n) =>
  read(join(here, n + ".mjs")),
);
const startup = `
const data = JSON.parse(document.getElementById("payload").textContent);
const models = {${Object.keys(model).join(",")}};
activate(data, figures(models), studies(models, data.tables));
`;
const slots = {
  NAV: nav,
  STYLE: read(join(here, "styles.css")),
  COUNT: names.size,
  EDITION: data.edition.slice(0, 12),
  DATA: JSON.stringify(data).replaceAll("<", "\\u003c"),
  BUNDLE: modules.join("\n") + startup,
};
if (/<\/script/i.test(slots.BUNDLE) || /<\/style/i.test(slots.STYLE))
  throw Error("Unsafe inline terminator");
const html = read(join(here, "shell.html")).replace(/%%(\w+)%%/g, (_, key) => {
  if (!Object.hasOwn(slots, key)) throw Error("Missing template key " + key);
  return slots[key];
});
const file = join(base, "research-workbench.html");
if (args.length) {
  if (read(file) !== html)
    throw Error("Stale workbench. Run node workbench/build.mjs from mathematical-foundations.");
} else writeFileSync(file, html);
console.log(
  args.length ? "Checked" : "Built",
  names.size,
  "declarations,",
  Object.keys(data.tables).length,
  "decision tables, edition",
  data.edition,
);
