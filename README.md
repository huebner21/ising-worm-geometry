# Inverse susceptibility and a circular arc for the cubic Ising model

K. Hübner · Mathematical physics · 17 December 2026

[Paper (PDF)](paper/Paper-I.pdf) · [TeX](paper/main.tex) · [Lean sources](https://github.com/huebner21/ising-worm-geometry/tree/main/Worm) · [Formalization scope](FORMALIZATION.md) · [Checks and logs](https://github.com/huebner21/ising-worm-geometry/tree/main/checks)

The paper gives a two-sided cut formula for inverse susceptibility on the infinite fixed-source worm graph. A closed joint numerical range determines the return coordinate. Removing returns and fixing the occupied source spoke produces two contact arcs. The outer real spectral edge λ<sub>∗</sub> of a fixed rational companion operator determines the critical coupling.

**K<sub>c</sub> = arctanh(λ<sub>∗</sub><sup>−2</sup>).**

The reduction to coupled path trees is exact. Evaluating the spectral edge independently in three dimensions remains open. The explicit two-dimensional value uses a planar criticality theorem.

## Build and verification

The project pins Lean 4.29.0 and Mathlib v4.29.0 in the Lake manifest. With Elan installed, run the following in the project root.

```sh
lake exe cache get
lake build Worm
lake env lean -DwarningAsError=true Audit.lean
python3 -B checks/check_geometry.py
python3 -B checks/check_square.py
```

The cache command is optional with an existing Mathlib build. All eight Lean modules and the aggregate target were built from fresh project outputs against the pinned dependencies. The dependency audit covers 98 public theorems. Formal coverage is partial. In particular the statement about the actual infinite Ising model is not a single machine-checked theorem. See [the list of exact hypotheses](FORMALIZATION.md) before citing this project.

Both Python checks use the standard library, Python 3.10 or later. Compare their outputs with [the geometry log](checks/geometry.log) and [the square calibration log](checks/square.log). The calculations are consistency checks. No fit to a critical coupling is used.

## Manuscript

From `paper/` run the following twice using pdfLaTeX with the newpx fonts.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
```

The vector figure is included and marked schematic. To regenerate it, run `python3 ../checks/figure.py` from that same directory with ReportLab installed. Different TeX or ReportLab versions may change binary PDF output.

The article includes the prior-work comparison and an AI disclosure. K. Hübner directed the research. OpenAI Codex contributed extensively to the arguments, drafting, implementation, literature searches and internal checks. External review remains independent of this work.

The manuscript and its figure are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) by [K. Hübner](https://orcid.org/0009-0001-6425-9527).
