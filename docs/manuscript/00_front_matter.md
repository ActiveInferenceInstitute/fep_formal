---
autoEqnLabels: true
author:
  - {{publication.author.name}}
---

```{=html}
<style id="fep-publication-ink">
:root {
  color-scheme: only light;
  --brand-1: #b00000;
  --web-bg: white;
  --web-surface: white;
  --web-text: black;
  --web-border: #aaa;
}
body, .toc, code, pre, pre.sourceCode { background: white; color: black; }
pre.sourceCode code span, .figure-caption { color: black; }
h1, h2, h3, h4, h5, h6 { color: black; border-color: var(--brand-1); }
th, td, img, .figure img { border-color: var(--web-border); }
th, .skip-link, .skip-link:visited { background: black; color: white; }
a, a:visited, .toc a, #TOC a, .figure-full-size-label { color: var(--brand-1); }
a:focus-visible, .table-scroll:focus-visible, .figure-full-size-link:focus-visible {
  outline-color: var(--brand-1);
}
</style>
```

{{publication.author.affiliation}} · [{{publication.author.email}}](mailto:{{publication.author.email}}) · [ORCID]({{publication.author.orcid}})

Every count in this document is computed at render time from one checkout. That checkout is `{{source.short_commit}}` (`git describe`: `{{source.describe}}`, committed {{source.commit_date}}, uncommitted changes present: `{{source.dirty}}`), rendered {{source.render_date}}, and its sources are browsable at [`{{source.published_ref}}`]({{publication.repository_url}}/tree/{{source.published_ref}}). This is the 2.2.0 edition of the manuscript, identified by DOI [10.5281/zenodo.25614386](https://doi.org/10.5281/zenodo.25614386). The date on the title page is the version date recorded for 2.2.0 in `CITATION.cff`. The edition was rendered from the source commit above, which follows the `v2.2.0` software release; use that commit to reproduce the results. {{source.published_note}}

# Graphical Abstract {#sec:graphical_abstract}

![{{publication.graphical_abstract.alt_text}}]({{publication.graphical_abstract.render_path}}){#fig:graphical_abstract width=90%}
