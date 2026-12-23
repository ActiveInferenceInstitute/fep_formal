// Browser-only rendering; pure calculations live in model.mjs.
export const fmt = value => {
  if (!Number.isFinite(value)) return "∞";
  if (Math.abs(value) < 1e-12) return "0";
  return String(Number(value.toFixed(4)));
};

export function lineChart(width, height, series, xlabel, ylabel) {
  const xs = series.flatMap(s => s.points.map(p => p[0]));
  const ys = series.flatMap(s => s.points.map(p => p[1]));
  const xlo = Math.min(...xs), xhi = Math.max(...xs);
  const rawLo = Math.min(...ys), rawHi = Math.max(...ys);
  const span = Math.max(1e-9, rawHi - rawLo);
  const ylo = rawLo - 0.15 * span, yhi = rawHi + 0.15 * span;
  const x0 = 46, x1 = width - 16, y0 = 14, y1 = height - 38;
  const sx = x => x0 + ((x - xlo) / (xhi - xlo || 1)) * (x1 - x0);
  const sy = y => y1 - ((y - ylo) / (yhi - ylo || 1)) * (y1 - y0);
  const zero = ylo <= 0 && yhi >= 0
    ? `<line x1="${x0}" y1="${sy(0).toFixed(2)}" x2="${x1}" y2="${sy(0).toFixed(2)}" stroke="#c6d5d5" stroke-width="1" stroke-dasharray="2 4"/>`
    : "";
  const axes = `<line x1="${x0}" y1="${y1}" x2="${x1}" y2="${y1}" stroke="#172f41" stroke-width="1.2"/>`
    + `<line x1="${x0}" y1="${y0}" x2="${x0}" y2="${y1}" stroke="#172f41" stroke-width="1.2"/>`
    + `<text x="${(x0 + x1) / 2}" y="${y1 + 27}" text-anchor="middle" font-size="10" fill="#546872">${xlabel}</text>`
    + `<text x="12" y="${(y0 + y1) / 2}" text-anchor="middle" font-size="10" fill="#546872" transform="rotate(-90 12 ${(y0 + y1) / 2})">${ylabel}</text>`
    + `<text x="${x0}" y="${y1 + 14}" font-size="9" fill="#546872">${fmt(xlo)}</text>`
    + `<text x="${x1}" y="${y1 + 14}" font-size="9" text-anchor="end" fill="#546872">${fmt(xhi)}</text>`
    + `<text x="${x0 - 5}" y="${y1 + 3}" font-size="9" text-anchor="end" fill="#546872">${fmt(ylo)}</text>`
    + `<text x="${x0 - 5}" y="${y0 + 8}" font-size="9" text-anchor="end" fill="#546872">${fmt(yhi)}</text>`;
  const paths = series.map(s => {
    const d = s.points.map(([x, y], i) => `${i ? "L" : "M"}${sx(x).toFixed(2)},${sy(y).toFixed(2)}`).join(" ");
    return `<path d="${d}" fill="none" stroke="${s.color}" stroke-width="2"${s.dash ? ' stroke-dasharray="5 4"' : ""}/>`;
  }).join("");
  const marks = series.flatMap(s => s.marks || []).map(([x, y]) =>
    `<circle cx="${sx(x).toFixed(2)}" cy="${sy(y).toFixed(2)}" r="3.5" fill="#a63d20" stroke="#fff" stroke-width="1.5"/>`).join("");
  return `<svg viewBox="0 0 ${width} ${height}" role="img" aria-label="${ylabel}">${axes}${zero}${paths}${marks}</svg>`;
}

export function barChart(width, height, values, labels, ariaLabel = "offer values") {
  const x0 = 24, x1 = width - 12, y0 = 16, y1 = height - 32;
  const lo = Math.min(0, ...values), hi = Math.max(0, ...values);
  const sy = y => y1 - ((y - lo) / (hi - lo || 1)) * (y1 - y0);
  const zero = sy(0), slot = (x1 - x0) / values.length;
  const bars = values.map((value, i) => {
    const cx = x0 + slot * (i + 0.5);
    const top = sy(Math.max(0, value)), bottom = sy(Math.min(0, value));
    const fill = value > 0 ? "#006e68" : "#9bb5b3";
    return `<rect x="${(cx - slot * 0.3).toFixed(2)}" y="${top.toFixed(2)}" width="${(slot * 0.6).toFixed(2)}" height="${Math.max(1, bottom - top).toFixed(2)}" fill="${fill}"/>`
      + `<text x="${cx.toFixed(2)}" y="${y1 + 14}" text-anchor="middle" font-size="9" fill="#546872">${labels[i]}</text>`
      + `<text x="${cx.toFixed(2)}" y="${(top - 4).toFixed(2)}" text-anchor="middle" font-size="9" fill="#172f41">${fmt(value)}</text>`;
  }).join("");
  return `<svg viewBox="0 0 ${width} ${height}" role="img" aria-label="${ariaLabel}"><line x1="${x0}" y1="${zero}" x2="${x1}" y2="${zero}" stroke="#172f41" stroke-width="1.2"/>${bars}</svg>`;
}

export function results({figure, metrics, observation}) {
  return `<div class="plot">${figure}</div><div class="details"><dl>${metrics.map(([label, value]) =>
    `<div><dt>${label}</dt><dd>${value}</dd></div>`).join("")}</dl><p>${observation}</p></div>`;
}

export function activate(pages) {
  document.querySelectorAll("article").forEach((article, i) => {
    const inputs = Array.from(article.querySelectorAll("input,select"));
    const {controls, view} = pages[i];
    const update = () => {
      const values = inputs.map((input, j) => {
        const c = controls[j], value = Number(input.value);
        const text = c.show ? c.show(value) : String(value);
        article.querySelectorAll("output")[j].textContent = text;
        input.setAttribute("aria-valuetext", text);
        return value;
      });
      article.querySelector(".results").innerHTML = results(view(values));
    };
    article.addEventListener("input", update);
    article.querySelector("button").addEventListener("click", () => {
      inputs.forEach((input, j) => { input.value = controls[j].value; });
      update();
    });
    update();
  });
  document.querySelector("#print").addEventListener("click", () => window.print());
  document.body.classList.add("interactive");
}
