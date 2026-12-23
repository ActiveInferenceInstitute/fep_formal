// Build the offline finite-report lab from the same modules used by the tests.
import {readFileSync, writeFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {dirname, join} from "node:path";
import * as model from "./model.mjs";
import * as reader from "./reader.mjs";
import {pages as makePages} from "./pages.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const read = name => readFileSync(join(here, name), "utf8");
const pages = makePages(model);
const repo = "https://github.com/ActiveInferenceInstitute/fep_formal/blob/main/";
const guide = repo + "specs/mathematical-foundations/README.md";
const number = i => String(i + 1).padStart(2, "0");

function links([path, ...names]) {
  const present = read("../../../" + path).split("\n");
  return names.map(name => {
    const line = present.findIndex(s => s.includes("namespace " + name) || s.includes("end " + name));
    const suffix = line >= 0 ? `#L${line + 1}` : "";
    return `<a href="${repo}${path}${suffix}">${name}</a>`;
  }).join(" ");
}

function article(page, index) {
  const controls = page.controls.map((c, j) => {
    const id = `${page.id}-${j}`;
    return `<div><label for="${id}">${c.label}</label><output for="${id}">${c.show(c.value)}</output>`
      + `<input id="${id}" type="range" min="${c.min}" max="${c.max}" value="${c.value}"></div>`;
  }).join("");
  const defaults = page.controls.map(c => c.value);
  return `<article id="${page.id}" aria-labelledby="title-${index}">
  <header><span>${number(index)} / ${page.label}</span><span>${page.chapter}</span></header>
  <h2 id="title-${index}">${page.question}</h2>
  <p class="lead">${page.lead}</p>
  <div class="controls">${controls}<button aria-label="Reset ${page.label.toLowerCase()}">Reset</button></div>
  <div class="results" aria-live="polite" aria-atomic="true">${reader.results(page.view(defaults))}</div>
  <div class="rule">${page.rule}</div>
  <div class="notes"><div><h3>Why it holds</h3><p>${page.why}</p></div><div><h3>Try this</h3><p>${page.try}</p></div></div>
  <div class="check"><h3>Check by hand</h3><p>${page.check}</p></div>
  <footer>Lean sources ${page.owners.map(links).join(" ")}</footer>
  <aside>FEP_Formal / Finite report lab <span>${number(index)} / ${number(pages.length)}</span></aside>
</article>`;
}

const strip = source => source
  .replace(/^import .*;$\n?/gm, "")
  .replace(/^export /gm, "");
const inline = ["model", "reader", "pages"].map(name => strip(read(name + ".mjs"))).join("\n");
const css = `
*{box-sizing:border-box}:root{--ink:#172f41;--teal:#006e68;--rust:#a63d20;--line:#c6d5d5;--mist:#edf5f4;--paper:#fff;--serif:Georgia,"Times New Roman",serif;color:var(--ink);background:#f2f3ef;font:17px/1.48 system-ui,sans-serif}
body{margin:auto;padding:0 22px 2rem;max-width:1100px}h1,h2,h3,p,dl,dd{margin:0}a{color:var(--teal);text-underline-offset:.18em}
:focus-visible{outline:3px solid var(--rust);outline-offset:3px}.brand,header,h3,aside{font:700 .79rem/1.4 system-ui,sans-serif;letter-spacing:.09em;text-transform:uppercase;color:var(--teal)}
.intro{padding:44px 0 30px}.intro p{max-width:77ch}h1,h2{font:400 clamp(2.05rem,5.1vw,3.65rem)/1.08 var(--serif);letter-spacing:-.035em;margin:.8rem 0}h2{font-size:clamp(1.9rem,4.3vw,2.65rem)}
nav{display:flex;align-items:center;gap:.55em 1.35em;flex-wrap:wrap;border-top:1px solid var(--ink);padding:.85rem 0;background:#f2f3ef;font-size:.86rem;font-weight:650;position:sticky;top:0;z-index:1}nav a{text-decoration:none}
button{color:var(--teal);font:600 .88rem system-ui,sans-serif;background:#fff;border-radius:5px;border:1px solid var(--teal);cursor:pointer;padding:.45em .9em}button:hover{background:var(--teal);color:#fff}#print{margin-left:auto}
article{background:var(--paper);padding:34px 44px;margin-bottom:32px;border-top:4px solid var(--teal);scroll-margin-top:80px;box-shadow:0 4px 10px #172f4108}header,aside{display:flex;justify-content:space-between;flex-wrap:wrap;gap:.35rem}header span+span{text-transform:none;color:#546872;font-size:.74rem}
.controls{display:grid;grid-template-columns:repeat(2,1fr);align-items:center;gap:18px 30px;margin-top:1.2rem;background:var(--mist);padding:16px 20px;font-size:.95rem;border-radius:7px}.controls output{float:right;font-variant-numeric:tabular-nums;font-weight:700;color:var(--teal)}
input[type=range]{width:100%;display:block;margin:5px 0 0;accent-color:var(--teal);min-height:31px;cursor:pointer}
.results{display:grid;grid-template-columns:1.8fr 1fr;gap:4%;align-items:center;margin:1.25rem 0}.plot svg{display:block;width:100%}.details{font-size:.94rem}
dl div{border-bottom:1px solid var(--line);padding:.28rem 0;display:flex;gap:4px;align-items:baseline;justify-content:space-between;flex-wrap:wrap}dd{font:600 1.38rem/1.25 var(--serif);font-variant-numeric:tabular-nums;color:var(--teal)}.details p{margin-top:.86em}
.rule{background:#faf3ec;border-left:4px solid var(--rust);color:#74321f;padding:12px 20px;font:1.2rem/1.35 var(--serif)}.notes{display:grid;grid-template-columns:1fr 1fr;gap:5%;margin:1.35rem 0;font-size:.94rem}h3{margin-bottom:.34rem}.notes div+div h3{color:var(--rust)}
.check{margin:0 0 1.1rem;background:var(--mist);font-size:.94rem;padding:.9rem 1rem}footer{border-top:1px solid var(--line);padding-top:.85rem;font-size:.82rem}footer a{margin-left:.7em;font:.91em ui-monospace,monospace}aside,body:not(.interactive) :is(button,input){display:none}
@media(max-width:760px){:root{font-size:16px}body{padding:0 10px}article{padding:18px 14px}.controls,.notes,.results{grid-template-columns:1fr;gap:16px}.rule{font-size:1.05rem}header span{width:100%}}
@page{size:A4;margin:15mm}@media print{:root{background:#fff;font-size:12pt;print-color-adjust:exact}body{max-width:none;padding:0}.intro,nav,button,input{display:none}article{display:flex;flex-direction:column;padding:6mm 0 0;margin:0;min-height:264mm;box-shadow:none;break-after:page;break-inside:avoid}article:last-child{break-after:auto}aside{display:flex;margin-top:auto;border-top:1px solid var(--line);padding-top:3mm;font-size:8pt}}
`;
const html = `<!doctype html>
<html lang="en">
<head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Finite report lab · FEP_Formal</title><style>${css}</style></head>
<body>
<div class="intro"><div class="brand">FEP_Formal / Mathematical methods</div>
<h1>Finite reports, budgets and uncertainty</h1>
<p>Six finite experiments. Change the settings to test the exact worst-case saving, the capacity price certificate, the minimax lottery, the two-budget source-uncertainty guarantee, fixed-report-marginal contamination and asymmetric mismatch costs. Every calculation runs locally; the linked Lean files state the hypotheses and proofs.</p>
<noscript>Enable JavaScript to change the settings. The figures below show the worked examples.</noscript></div>
<nav aria-label="Experiments">${pages.map((p, i) => `<a href="#${p.id}">${number(i)} ${p.label}</a>`).join("")}
<a href="${guide}">Proof guide ↗</a><button id="print">Print</button></nav>
<main>${pages.map(article).join("\n")}</main>
<script type="module">
${inline}
const reportModel = {
  safeReport, safeRevise, capacityReport, mixtureLottery, sourceUncertainty,
  radiusDeficit, sourceAttainable, marginalReport, asymmetricReport, asymmetricWorst,
};
activate(pages(reportModel));
</script>
</body>
</html>
`;
const outputPath = join(here, "..", "report-lab.html");
const args = process.argv.slice(2);
if (args.length > 1 || (args.length === 1 && args[0] !== "--check")) throw Error("Usage: node report-lab/build.mjs [--check]");
if (args.length) {
  if (readFileSync(outputPath, "utf8") !== html) throw Error("Stale output: report-lab.html");
  console.log("Checked report-lab.html");
} else {
  writeFileSync(outputPath, html);
  console.log("Built report-lab.html");
}
