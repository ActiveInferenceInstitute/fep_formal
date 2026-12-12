// SVG primitives. The palette and labels also travel with the standalone figure.
const ink = "#172f41", teal = "#006e68", rust = "#af4224", grid = "#cfdedc";
const light = "#c7eae3", sand = "#f9e1ce";
const num = (v, digits = 3) => v === Infinity ? "∞" : Number(v.toFixed(digits)).toString();
const percent = p => num(100 * p, 1) + "%";
const line = (x, y, u, v, color = grid, w = 1, dash = "") =>
  `<line x1="${x}" y1="${y}" x2="${u}" y2="${v}" stroke="${color}" stroke-width="${w}" stroke-dasharray="${dash || "none"}"/>`;
const box = (x, y, w, h, fill, r = 5) =>
  `<rect x="${x}" y="${y}" width="${w}" height="${h}" rx="${r}" fill="${fill}"/>`;
const word = (x, y, s, color = ink, size = 16, align = "middle", weight = 500) =>
  `<text x="${x}" y="${y}" fill="${color}" font-size="${size}" text-anchor="${align}" font-weight="${weight}">${s}</text>`;
const dot = (x, y, r, c) => `<circle cx="${x}" cy="${y}" r="${r}" fill="${c}"/>`;
const svg = (title, body) =>
  `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 560 312" font-family="Arial, sans-serif" role="img" aria-label="${title}">
  <title>${title}</title>${box(0, 0, 560, 312, "#ffffff", 0)}${body}</svg>`;

export function informationPlot(series, n) {
  const x = k => 63 + 58 * k, y = v => 241 - 172 * v;
  const current = series[n];
  let g = word(14, 27, "Information about one bit", ink, 18, "start", 700);
  for (const [u, label, c, dash] of [[262, "Fresh reads", teal, ""], [413, "Copies", rust, "6 4"]]) {
    g += line(u, 21, u + 25, 21, c, 3, dash) + word(u + 32, 27, label, c, 16, "start");
  }
  for (const v of [0, 0.25, 0.5, 0.75, 1]) {
    g += line(x(0), y(v), x(8), y(v)) + word(51, y(v) + 5, v, ink, 15, "end");
  }
  g += line(x(n), 47, x(n), 241, ink, 1.4, "3 4");
  for (const [i, v] of series.entries()) {
    g += word(x(i), 266, i, i === n ? teal : ink, 16, "middle", i === n ? 800 : 400);
    if (i === 0) continue;
    for (const [key, c, dash] of [["bits", teal, ""], ["copied", rust, "6 4"]]) {
      g += line(x(i - 1), y(series[i - 1][key]), x(i), y(v[key]), c, 3, dash);
    }
    g += dot(x(i), y(v.bits), i === n ? 7 : 4, teal);
  }
  g += box(x(n) - 4, y(current.copied) - 4, 8, 8, rust, 0);
  g += word(295, 298, "Number of reports", ink, 16);
  return svg(`After ${n} reports, ${num(current.bits)} bits for fresh reads and ${num(current.copied)} for copies.`, g);
}

export function pricePlot({ adaptive, committed, saving }) {
  let g = word(14, 29, "Expected total loss", ink, 18, "start", 700);
  for (const t of [0, 1/8, 1/4, 3/8, 1/2]) {
    const x = 125 + 704 * t;
    g += line(x, 57, x, 247) + word(x, 273, num(t), ink, 15);
  }
  [adaptive, ...committed, 1/2].forEach((cost, i) => {
    const y = 71 + 46 * i, c = i === 0 ? teal : i === 3 ? "#536777" : rust;
    g += word(112, y + 18, ["Adaptive", "A only", "B only", "Stop"][i], c, 16, "end", 600);
    g += box(125, y, cost * 704, 25, c, 3) + word(135 + cost * 704, y + 18, num(cost, 5), ink, 15, "start");
  });
  g += word(300, 302, "Fees + probability of error", ink, 16);
  return svg(`Adaptive loss ${num(adaptive, 5)}. Saving ${num(saving, 5)} against the better single sensor.`, g);
}

export function splitPlot({ law, before, squared }) {
  const y = x => 59 + 215 * x;
  let g = word(80, 29, "Two atoms", ink, 18, "middle", 700)
    + word(477, 29, "Three atoms", ink, 18, "middle", 700);
  let t = 0;
  law.forEach((mass, i) => {
    const left = y(t), right = left + (i - 1) * 9, h = mass * 215;
    const c = [teal, rust, "#774835"][i];
    g += `<path d="M118 ${left} C235 ${left} 325 ${right} 442 ${right} v${h} C325 ${right+h} 235 ${left+h} 118 ${left+h} Z" fill="${[light, sand, "#e7c5b7"][i]}"/>`;
    g += box(440, right, 16, h, c, 0) + word(467, right + h/2 + 5, percent(mass), c, 16, "start", 600);
    t += mass;
  });
  const p = law[0];
  g += box(104, y(0), 15, 215*p, teal, 0) + box(104, y(p), 15, 215*(1-p), rust, 0)
    + word(91, y(p/2)+5, percent(p), teal, 16, "end", 600)
    + word(91, y((1+p)/2)+5, percent(1-p), rust, 16, "end", 600);
  return svg(`Split the second atom. Fisher energy stays ${num(before)}, squared Euclidean length falls to ${num(squared)}.`, g);
}

export function scalingPlot(trace, step) {
  const { mass, residual } = trace[step];
  let g = word(12, 29, "Endpoint law", ink, 18, "start", 700)
    + word(277, 29, "Larger marginal TV error", ink, 18, "start", 700);
  for (const k of [0, 1]) {
    g += word(90 + k*96, 76, "End " + k) + word(41, 126 + k*79, "Start " + k, ink, 13, "end");
  }
  mass.forEach((m, i) => {
    const x = 44 + i%2 * 96, y = 88 + Math.floor(i/2) * 79;
    g += box(x, y, 92, 75, m === 0 ? "#f2f1ed" : m < 0.2 ? light : m < 0.32 ? teal : ink);
    g += word(x + 46, y + 44, num(m, 4), m < 0.2 ? ink : "white", 17, "middle", 600);
  });
  const x = k => 311 + k*18.75, y = e => 243 - 620*e;
  for (const e of [0, 0.125, 0.25]) {
    g += line(x(0), y(e), x(12), y(e)) + word(304, y(e)+5, e, ink, 14, "end");
  }
  for (const [i, t] of trace.entries()) {
    if (i) g += line(x(i-1), y(trace[i-1].residual), x(i), y(t.residual), rust, 2.5);
    g += dot(x(i), y(t.residual), i === step ? 6 : 3, rust);
    if (i%3 === 0) g += word(x(i), 265, i, ink, 15);
  }
  g += line(x(step), 62, x(step), 243, ink, 1.3, "3 4") + word(424, 296, "Rescalings");
  return svg(`Step ${step}. Row-major cells ${mass.map(v => num(v, 4)).join(", ")}. Maximum TV error ${num(residual, 8)}.`, g);
}

export function cyclePlot({ p, q, current }) {
  let g = word(12, 28, "One step on the cycle", ink, 18, "start", 700);
  // Draw along each directed segment in its own local coordinate system.
  const points = [[154, 77], [265, 252], [43, 252]];
  for (const [i, [x, y]] of points.entries()) {
    const [u, v] = points[(i+1)%3];
    const d = Math.hypot(u-x,v-y), angle = Math.atan2(v-y,u-x)*180/Math.PI;
    for (const [prob, c, reverse] of [[p, teal, false], [q, rust, true]]) {
      if (prob === 0) continue;
      const transform = reverse ? `translate(${d},0) rotate(180)` : "";
      g += `<g transform="translate(${x},${y}) rotate(${angle}) ${transform}">`
        + line(29, -10, d-44, -10, c, 2+10*prob)
        + `<path d="M${d-29} -10 l-18 -9 v18 Z" fill="${c}"/></g>`;
    }
    g += dot(x, y, 27, ink) + word(x, y+7, i, "white", 20, "middle", 600);
  }
  g += word(154, 185, "⅓ each", ink, 19, "middle", 600);
  [[teal, "Clockwise", p], [rust, "Counterclockwise", q], [ink, "Stay in place", 1/4]].forEach(([c, s, value], i) => {
    g += box(316, 69+78*i, 6, 50, c, 1) + word(335, 85+78*i, s, c, 17, "start")
      + word(335, 116+78*i, percent(value), c, 25, "start", 600);
  });
  return svg(`Uniform state masses. Clockwise current ${num(current)} per edge.`, g);
}

// The segments and the labels below each bar have the same left-to-right order.
export function observerPlot({initial, transition, sensor, reports, terminal, reverse}) {
  const total = initial + transition + sensor;
  const colors = [teal, rust, ink];
  const rows = [
    ["By model component", ["Prior", "Transitions", "Sensors"], [initial, transition, sensor]],
    ["By what the reports retain", ["Reports", "Final belief", "Reverse steps"], [reports, terminal, reverse]],
  ];
  let g = line(14, 154, 546, 154), description = "";
  for (const [i, [heading, labels, costs]] of rows.entries()) {
    const y = 26 + 156*i, sum = costs.reduce((a, b) => a + b);
    g += word(14, y, heading, ink, 19, "start", 700)
      + word(546, y, num(sum, 5) + " nats", ink, 18, "end", 600);
    description += heading + ". Total " + num(sum, 5) + " nats. ";
    let x = 14;
    costs.forEach((cost, j) => {
      const w = 532*cost/total, u = 14 + 180*j;
      g += box(x, y+16, w, 30, colors[j], 0) + box(u, y+63, 5, 48, colors[j], 0)
        + word(u+15, y+79, labels[j], colors[j], 18, "start", 600)
        + word(u+15, y+108, num(cost, 5), ink, 22, "start", 600);
      description += labels[j] + " " + num(cost, 5) + ". ";
      x += w;
    });
  }
  return svg(description.trim(), g);
}
