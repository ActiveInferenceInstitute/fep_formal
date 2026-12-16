```latex
% ── Page Geometry (tight margins for dense scholarly layout) ──────
\usepackage[margin=1cm, top=1.2cm, bottom=1.2cm, heightrounded]{geometry}
% Keep the page-number footer inside the sheet without changing the text area.
\setlength{\footskip}{18pt}

% ── Color Support ─────────────────────────────────────────────────
\usepackage{xcolor}
\definecolor{fepred}{HTML}{B00000}

% ── Mathematics ───────────────────────────────────────────────────
\usepackage{amsmath}
\usepackage{amssymb}
\usepackage{mathtools}
\usepackage{amsthm}
\usepackage{bm}

% ── Code Listings ────────────────────────────────────────────────
\usepackage{listings}
\usepackage{fvextra}
\RecustomVerbatimEnvironment{Highlighting}{Verbatim}{
  commandchars=\\\{\},
  breaklines=true,
  breakanywhere=true,
  % Pandoc wraps every token of highlighted code in a \XxxTok macro. Without
  % this, fvextra cannot break inside those macro arguments, so breaklines and
  % breakanywhere are inert for Lean listings and an over-long line runs into
  % the margin instead of wrapping.
  breaknonspaceingroup=true
}
\lstset{
  basicstyle=\ttfamily\footnotesize,
  breaklines=true,
  frame=single,
  captionpos=b,
  numbers=left,
  numberstyle=\tiny,
  keywordstyle=\color{black}\bfseries,
  commentstyle=\color{gray}\itshape,
  stringstyle=\color{fepred}
}
\lstdefinelanguage{lean4}{
  keywords={theorem,lemma,def,structure,class,instance,variable,import,open,namespace,end,by,exact,rw,apply,simp,linarith,nlinarith,positivity,ring,norm_num,have,show,calc,match,fun,let,where},
  comment=[l]{--},
  morecomment=[s]{/-}{-/},
  string=[b]"
}

% ── Tables & Layout ──────────────────────────────────────────────
\usepackage{booktabs}
\usepackage{longtable}
\usepackage{tabularx}
\usepackage{multirow}

% ── Line-breaking tolerances ─────────────────────────────────────
% Lean identifiers (e.g. ``MeasurableSpace.borel_eq_generateFrom_Ico``) and
% inline code spans frequently break the right margin. Pandoc already
% sets ``\emergencystretch=3em`` and loads ``microtype``; bumping these
% three knobs cuts the overfull-hbox count by roughly a third without
% noticeably increasing interword spacing in normal prose.
\setlength{\emergencystretch}{4em}
\hbadness=2000
\tolerance=4000

% ── Cross-referencing (red hyperlinks: internal, URL, citations) ──
% hyperref is loaded by Pandoc's default template (via bookmark), so
% re-loading it here triggers an option clash. Instead, queue our color
% scheme before the template loads it, and reapply via \hypersetup once
% the document begins (also covers any later override by the template).
\PassOptionsToPackage{colorlinks=true,linkcolor=fepred,urlcolor=fepred,citecolor=fepred,anchorcolor=fepred}{hyperref}
% Replace Pandoc's syntax palette after its generated token definitions.
% Retain bold and italic cues when a reader prints without colour.
\newcommand{\FEPCodeText}[1]{#1}
\newcommand{\FEPCodeKeyword}[1]{\textbf{#1}}
\newcommand{\FEPCodeComment}[1]{\textit{#1}}
\newcommand{\FEPCodeLiteral}[1]{\textcolor{fepred}{#1}}
\makeatletter
\AddToHook{begindocument/end}{%
  \hypersetup{colorlinks=true,allcolors=fepred}%
  \@for\FEPTok:=Attribute,BaseN,BuiltIn,Char,Constant,DataType,DecVal,Extension,Float,Function,Normal,Operator,Other,Preprocessor,SpecialChar,Variable,VerbatimString\do{%
    \expandafter\let\csname\FEPTok Tok\endcsname\FEPCodeText}%
  \@for\FEPTok:=ControlFlow,Import,Keyword\do{%
    \expandafter\let\csname\FEPTok Tok\endcsname\FEPCodeKeyword}%
  \@for\FEPTok:=Annotation,Comment,CommentVar,Documentation,Information\do{%
    \expandafter\let\csname\FEPTok Tok\endcsname\FEPCodeComment}%
  \@for\FEPTok:=Alert,Error,SpecialString,String,Warning\do{%
    \expandafter\let\csname\FEPTok Tok\endcsname\FEPCodeLiteral}%
}
\makeatother
% Pandoc loads bookmark (and therefore hyperref) after header includes. Queue
% cleveref after bookmark so cross-references are defined in the preamble and
% retain the package ordering required by cleveref.
\AddToHook{package/bookmark/after}{\RequirePackage{cleveref}}
% Headings that name real identifiers (``lean_verifier.py``,
% ``verify_batch(max_workers=1)``, ``FEP_FORMAL_VERIFY_VERBOSE=1``) reach
% hyperref's PDF-string sanitizer as a catcode-8 ``_``: Pandoc writes the
% heading as \texorpdfstring{visible}{plain text}, and the plain-text branch
% carries the raw character. hyperref drops every catcode-8 token with
% ``Token not allowed in a PDF string ... removing `subscript'``
% (hyperref.sty:1473), so the visible heading stayed correct while the bookmark
% pane named symbols that do not exist: ``leanverifier.py``,
% ``verifybatch(maxworkers=1)``, ``FEPLEANVERIFYVERBOSE=1``.
%
% \pdfstringdefDisableCommands cannot reach this, because the offending token
% is the bare character rather than \_. The underscore package makes ``_``
% active and, under hyperref's \if@safe@actives, expands it to \string_ --
% a catcode-12 underscore that survives the sanitizer. Math subscripts are
% unaffected (the package routes \ifmmode to \sb) and verbatim is untouched.
\usepackage{underscore}
\AddToHook{package/bookmark/after}{%
  \pdfstringdefDisableCommands{%
    \def\textunderscore{\string_}%
  }%
}

% ── Styled theorem/code panels ───────────────────────────────────
% tcolorbox intentionally NOT loaded: the only style it defined (lean4box)
% is referenced by no manuscript section, and tcolorbox is absent from a
% TeX Live basic install, which aborted every PDF render. Re-add the
% package here together with its first real use, not before.

% ── Theorem environments ─────────────────────────────────────────
\theoremstyle{definition}
\newtheorem{theorem}{Theorem}[section]
\newtheorem{definition}[theorem]{Definition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{remark}[theorem]{Remark}
\newtheorem{example}[theorem]{Example}

% ── FEP-specific operators ────────────────────────────────────────
\DeclareMathOperator{\KL}{KL}
% G(π) notation for Expected Free Energy, following Parr & Friston (2022)
\DeclareMathOperator{\EFE}{G}
\DeclareMathOperator{\FE}{F}
\DeclareMathOperator{\Ent}{H}
\DeclareMathOperator{\ELBO}{ELBO}
\DeclareMathOperator{\softmax}{softmax}
\newcommand{\E}{\mathbb{E}}
\newcommand{\R}{\mathbb{R}}
\newcommand{\N}{\mathbb{N}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\Q}{\mathbb{Q}}
\newcommand{\Prob}{\mathbb{P}}
% Local notation for variational free energy. Distinguish functionals by their arguments.
\newcommand{\VFE}{\widetilde{F}}
% Generative model notation
\newcommand{\gen}[1]{p(#1)}
\newcommand{\rec}[1]{q(#1)}

% Unicode-capable mono font for Lean code listings. Pandoc's Highlighting
% (fancyvrb) environment defaults to \ttfamily = lmtt, which lacks the Greek
% and mathematical glyphs used in the catalogue. FreeSerif covers the complete
% audited prose glyph set.
%
% The code face is JuliaMono, not FreeMono. Lean 4 sources in this catalogue
% use Unicode subscript/superscript operator suffixes (``\circ\_m``, ``\otimes\_m``,
% ``\circ\_k``, ``\forall^m``, ``s^c``, ``\mu\_i``, ``\ldots`` = U+2098 U+2096 U+1D50
% U+209A U+1D62 U+1D9C). FreeMono contains none of them, so XeTeX dropped
% every occurrence silently and printed, among others, the complement lemma
% ``\mu s^c = 1 - \mu s`` as the false statement ``\mu s = 1 - \mu s``. JuliaMono
% is built for exactly this: full Subscripts-and-Superscripts (U+2070-U+209F)
% and Phonetic-Extensions coverage at fixed width. Verify a candidate face with
% ``fc-list ":charset=2098 2096 1D50 209A 1D62 1D9C" family`` before changing it,
% and keep the ``Missing character`` count in the render log at zero.
\usepackage{fontspec}
\setmainfont{FreeSerif}
\setmonofont{JuliaMono}[Scale=MatchLowercase]
\usepackage{ucharclasses}
\newfontfamily\leanunicodefont{FreeSerif}
\setTransitionsFor{MathematicalAlphanumericSymbols}{\leanunicodefont}{}

% Math font for unicode-math: Latin Modern Math has full BMP coverage
% including U+2223 (\mid), U+226A/226B (\ll/\gg), and the Greek/blackboard
% letters used throughout the FEP derivations. Without an explicit
% \setmathfont, unicode-math's fallback chain ends in lmroman text font
% (which lacks U+2223) and warns on every \mid in math mode.
\setmathfont{latinmodern-math.otf}
% ── Legible breaking of long identifiers ──────────────────────────
% The shared template defines \breaktt/\breakseq through seqsplit, whose
% \seqinsert hook is plain stretchable space: a break may fall between ANY two
% characters and leaves no mark. A catalogue table therefore printed
% ``FEP.FiniteKernel.comp_assoc`` as ``FEP.Fini`` / ``teKernel.comp_assoc`` and
% ``FEP.ActiveInference.posteriorState_mul_evidence`` as ``FEP.ActiveI`` /
% ``nference....``, which a reader cannot distinguish from the declaration's
% real spelling. Replace the hook with a discretionary that types a small grey
% continuation arrow at the end of the broken line. The arrow can never be part
% of a Lean name or a Mathlib module path, so the break is unambiguous.
% The cue must be a box: TeX admits only boxes, characters, kerns and rules
% inside a \discretionary, so neither a bare \textcolor (a whatsit) nor an
% inline formula is permitted there. It is typeset once into a box register and
% \copy-ed at each break point, because \seqsplit calls \seqinsert between
% every pair of characters and rebuilding the box would be paid for ~15000
% times per run.
\definecolor{fepbreak}{RGB}{130,130,130}
\newsavebox{\fepbreakbox}
\AtBeginDocument{%
  \savebox{\fepbreakbox}{\normalfont\tiny\textcolor{fepbreak}{\ensuremath{\hookrightarrow}}}}
\def\seqinsert{\ifmmode\allowbreak\else\discretionary{\copy\fepbreakbox}{}{}\fi}

% Code listings wrap under fvextra rather than seqsplit; give them the same cue
% on the continuation line so one document has one break convention.
\fvset{breaksymbolleft={\normalfont\tiny\color{fepbreak}$\hookrightarrow$},breaksymbolsepleft=2pt}

% ── Contents: number columns wide enough for the deepest numbering ─
% secnumdepth is 5 and the appendix numbers reach 15.100, 15.100.1 and
% 5.20.10.1. article's default \@dottedtocline number widths (2.3em / 3.2em /
% 4.1em / 5em) are too narrow for those, so 224 contents lines overflowed their
% number box and printed as ``15.100fep-100'' and ``15.100.1Lean sketch'' with
% the number welded to the title. Widen every level's number box and push each
% level's indent out by its parent's width so the columns still line up.
% One \AtBeginDocument line, deliberately. The slide pipeline builds its
% beamer header by keeping preamble lines that START with \newcommand,
% \renewcommand, \providecommand, \usepackage, \lstset or a comment, and
% drops everything else -- including \makeatletter. Written as five bare
% \renewcommand* lines, these are kept, rewritten to \providecommand*, and
% land in the deck with no \makeatletter around them, so beamer reads
% ``\l@s'' + ``ection'' and every deck dies on "Missing \begin{document}".
% Starting the line with \AtBeginDocument takes it off that allowlist, so the
% decks never see it while the combined PDF still gets it. \makeatletter must
% precede the line for \l@section and \@dottedtocline to tokenize.
\makeatletter
\AtBeginDocument{\renewcommand*\l@section{\@dottedtocline{1}{0em}{2.6em}}\renewcommand*\l@subsection{\@dottedtocline{2}{2.6em}{4.3em}}\renewcommand*\l@subsubsection{\@dottedtocline{3}{6.9em}{5.6em}}\renewcommand*\l@paragraph{\@dottedtocline{4}{12.5em}{6.4em}}\renewcommand*\l@subparagraph{\@dottedtocline{5}{18.9em}{7.2em}}}
\makeatother

% ── Document metadata carried into the PDF /Info dictionary ───────
% manuscript/config.yaml declares a subtitle and a keyword list; pandoc's
% \hypersetup carries only title, author and language, so both were dropped
% from the published PDF. The preamble is copied verbatim by the renderer and
% is never placeholder-substituted, so these two strings are a deliberate copy
% of config.yaml -- ``scripts/render_manuscript.py`` fails closed when they
% drift from it (see pdf_metadata_drift).
\hypersetup{
  pdfsubject={Preview 2.2.0 — AI-Driven Theorem Sketching and Verification for Active Inference and Bayesian Mechanics},
  pdfkeywords={free energy principle; active inference; bayesian mechanics; lean 4; formal verification; theorem proving; mathlib4; reproducible research; interactive theorem proving; variational inference; information geometry; LLM-ITP integration; execution-integrity pipeline; continuous-time Markov chains; measure theory formalization}}

% Fixed, source-generated mathematical abstracts following the template's cover.
% Scope to the article. Beamer shares the project preamble.
\makeatletter
\@ifclassloaded{beamer}{}{%
\AddToHook{env/titlepage/begin}{%
  \color{black}\hypersetup{allcolors=fepred}%
  \renewcommand{\Huge}{\fontsize{29}{33}\selectfont}%
}
\let\FEPOriginalContents\tableofcontents
\renewcommand{\tableofcontents}{\FEPVisualIntroduction\FEPOriginalContents}
}
\makeatother
\newcommand{\FEPVisualSheet}[7]{%
  \thispagestyle{empty}%
  \noindent\begin{minipage}[t][0.965\textheight][s]{\linewidth}
  \setlength{\parindent}{0pt}\setlength{\parskip}{0pt}%
  \color{black}\raggedright
  {\sffamily\bfseries\fontsize{10}{12}\selectfont\color{fepred}%
    FEP\quad / \quad GRAPHICAL ABSTRACT\hfill #1\par}%
  \vspace{5pt}{\color{fepred}\rule{\linewidth}{0.8pt}\par}%
  \vspace{16pt}%
  {\sffamily\bfseries\fontsize{25}{29}\selectfont #2\par}%
  \vspace{10pt}%
  {\fontsize{14}{19}\selectfont #3\par}%
  \vfill
  #4\par
  \vfill
  {\centering\fontsize{16}{21}\selectfont\color{fepred}$\displaystyle #5$\par}%
  \vspace{14pt}%
  {\fontsize{13}{18}\selectfont #6\par}%
  \vfill
  {\color{fepred}\rule{\linewidth}{0.5pt}\par}%
  \vspace{7pt}%
  {\sffamily\fontsize{10}{13}\selectfont\textbf{\color{fepred}#7}\hfill
    Worked example\quad / \quad\thepage\par}%
  \end{minipage}\par\clearpage}
\newcommand{\FEPVisualIntroduction}{%
  \setcounter{page}{2}%
  \FEPVisualSheet{I\quad / \quad FREE ENERGY}
    {When does a step reduce free energy?}
    {Fix a Gaussian observation. Move the trial mean towards
    the posterior mean with variance fixed at the posterior variance.
    Compare the exact unit-rate flow with one Euler update of length \(h\).}
    {\includegraphics[width=\linewidth,alt={The exact gap decays exponentially. The Euler gap vanishes at unit step and exceeds its initial value beyond two.}]{../figures/atlas-flow.png}}
    {\frac{\Delta F_{\rm flow}(h)}{\Delta F(0)}=e^{-2h}
    \qquad \frac{\Delta F_{\rm Euler}(h)}{\Delta F(0)}=(1-h)^2}
    {Here \(\Delta F\) is variational free energy above the surprisal and the initial
    gap is positive. A unit step reaches the posterior mean. A step of length two
    reflects the error without reducing its magnitude. The continuous descent
    law alone cannot guarantee a stable numerical update.}
    {GaussianFlow.lean\quad / \quad Mean dynamics}
  \FEPVisualSheet{II\quad / \quad INFORMATION GEOMETRY}
    {Which changes can the sensor see?}
    {Start with a uniform law \(q\) on four states. A sensor reports only which
    pair contains the state. For a second law \(p\), the field \(s=p/q-1\)
    measures the relative change at each state.}
    {\includegraphics[width=\linewidth,alt={Equal scores survive averaging within a pair. Opposite scores vanish, despite identical input energy.}]{../figures/atlas-fisher.png}}
    {\mathbb E_q[s^2]-\mathbb E_q[\mathbb E_q(s\mid Y)^2]
      =\mathbb E_q[\operatorname{Var}_q(s\mid Y)]}
    {The rows are two different perturbations of the same reference law.
    They start with equal Fisher energy. Only the first survives projection
    onto the report \(Y\). Preserving one direction gives no certificate
    for the other. The direction must match the pair of laws being compared.}
    {ObservationLoss.lean\quad / \quad Score projection}
  \FEPVisualSheet{III\quad / \quad PATH SPACE}
    {A current can disappear from view}
    {Start uniformly on a ring. The walk favours clockwise moves. Its time
    reversal exchanges clockwise and counterclockwise probabilities.
    A second observer sees only whether the walker occupies state zero.}
    {\includegraphics[width=\linewidth,alt={A three-state ring has greater clockwise transition probability. Full path divergence grows linearly but binary path divergence stays zero.}]{../figures/atlas-paths.png}}
    {D_{\rm KL}(P_n\Vert P_n^{\rm rev})=n\log 2
     \qquad D_{\rm KL}(K P_n\Vert K P_n^{\rm rev})=0}
    {Here \(P_n\) is the law of an \(n\)-step path and \(K\) reports the entire
    binary sequence. Reflecting the ring swaps states one and two, reverses
    the current and leaves every report unchanged. The reported path laws
    agree even though the full path laws disagree at every positive horizon.}
    {ObservationLoss.lean\quad / \quad Hidden path direction}
  \FEPVisualSheet{IV\quad / \quad ACTIVE INFERENCE}
    {A report can reverse a decision}
    {Let the preferred distribution be \(c=(0.45,0.05,0.50)\). Actions A and B
    predict \(p_A=(0.75,0.05,0.20)\) and \(p_B=(0.05,0.45,0.50)\).
    Merge the first two outcomes in all three distributions.}
    {\includegraphics[width=\linewidth,alt={Action A has lower expected free energy with the fine sensor. Action B exactly matches the grouped preferences.}]{../figures/atlas-choice.png}}
    {G(a)=D_{\rm KL}(p_a\Vert c)
      \qquad G_K(a)=D_{\rm KL}(Kp_a\Vert Kc)}
    {The fine observation reveals the state and the coarse map \(K\) is
    deterministic. Both have zero ambiguity, so the expected free energies
    here reduce to risks. Grouping erases B's mismatch with the preferences.
    Both scores decrease, but their ordering flips.}
    {ObservationLoss.lean\quad / \quad Policy comparison}
  \thispagestyle{empty}}


```
