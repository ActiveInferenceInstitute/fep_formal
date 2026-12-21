// Build-time only. The browser consumes checked, local inputs with no network.
import { readFileSync } from "node:fs";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

export const here = dirname(fileURLToPath(import.meta.url));
export const base = dirname(here);
export const read = (path) => readFileSync(path, "utf8").replaceAll("\r\n", "\n");
const hash = (text) => createHash("sha256").update(text).digest("hex");

function getJSON(command, args) {
  return JSON.parse(
    execFileSync(command, args, { cwd: base, encoding: "utf8", maxBuffer: 8 * 1024 * 1024 }),
  );
}

export function inputs() {
  const inventory = getJSON("bash", ["verify_decision_policy.sh", "--json"]);
  if (inventory.schema !== "fep-decision-inventory-v1") throw Error("Unknown inventory");
  const sources = {};
  for (const module of inventory.modules) {
    if (!/^[A-Za-z]\w*$/.test(module.name) || module.file !== module.name + ".lean")
      throw Error("Unexpected module path");
    const source = readFileSync(join(base, module.file), "utf8");
    if (hash(source) !== module.sha256) throw Error("Stale source " + module.file);
    sources[module.name] = source;
  }
  for (const row of inventory.theorems) {
    const line = sources[row.module].split("\n")[row.line - 1];
    if (!line?.includes(row.name.split(".").at(-1))) throw Error("Invalid line for " + row.name);
  }
  // Require the independent exact verifier to accept every budget before
  // including its result, even for tables without a dedicated Lean instance.
  const tables = getJSON(process.env.PYTHON || "python3", ["-IB", "workbench/tables.py"]);
  const payload = { inventory, sources, tables };
  const core = ["model", "study"].map((s) => read(join(here, s + ".mjs"))).join("\n");
  return { ...payload, edition: hash(JSON.stringify(payload) + "\n" + core) };
}
