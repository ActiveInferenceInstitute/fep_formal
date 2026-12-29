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

The title page gives the manuscript version and its recorded date. To reproduce the counts and proofs in this render, use checkout `{{source.short_commit}}` (`git describe` gives `{{source.describe}}`, committed {{source.commit_date}}, uncommitted changes present `{{source.dirty}}`). We rendered this snapshot on {{source.render_date}}. [Browse the source at `{{source.published_ref}}`.]({{publication.repository_url}}/tree/{{source.published_ref}}) {{source.published_note}}

# Graphical Abstract {#sec:graphical_abstract}

![{{publication.graphical_abstract.alt_text}}]({{publication.graphical_abstract.render_path}}){#fig:graphical_abstract width=90%}
