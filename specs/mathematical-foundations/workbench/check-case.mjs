// Recompute a reader export with the numerical model from this checkout.
// Reject a different edition or structure, even when displayed values round alike.
import { readFileSync } from "node:fs";
import { inputs } from "./source.mjs";
import * as model from "./model.mjs";
import { studies, checkCase } from "./study.mjs";

try {
  if (process.argv.length !== 3) throw Error("Usage: node workbench/check-case.mjs CASE.json");
  const saved = JSON.parse(readFileSync(process.argv[2], "utf8"));
  const data = inputs();
  checkCase(studies(model, data.tables), saved, data.edition);
  console.log("Reproduced", saved.experiment, "from", saved.edition, "(numerical evidence only).");
} catch (error) {
  console.error(error.message);
  process.exitCode = 1;
}
