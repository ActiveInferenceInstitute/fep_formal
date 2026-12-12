export function results({figure, metrics, observation, table = ""}) {
  return `<div class="plot">${figure}</div>
    <div class="details"><dl>${metrics.map(([label, value]) =>
      `<div><dt>${label}</dt><dd>${value}</dd></div>`).join("")}</dl>${table}
    <p>${observation}</p></div>`;
}

export function activate(pages) {
  document.querySelectorAll("article").forEach((article, i) => {
    const inputs = Array.from(article.querySelectorAll("input,select"));
    const {controls, view} = pages[i];
    const update = () => {
      const values = inputs.map((input, j) => {
        const c = controls[j], value = Number(input.value);
        const text = c.options ? c.options[value] : c.show(value);
        article.querySelectorAll("output")[j].textContent = text;
        if (!c.options) input.setAttribute("aria-valuetext", text);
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
