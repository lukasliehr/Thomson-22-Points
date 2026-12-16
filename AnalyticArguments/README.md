# Analytic arguments

[Read the paper](analytic_arguments.pdf) · [TeX source](analytic_arguments.tex) · [Proof with individual witnesses](PROOF.md) · [Sources](SOURCES.md)

*The Thomson problem for twenty-two points* describes the mathematical implications of the computations. Its numbered certificate statements give the precise hypotheses and conclusions used in the proof. File references in the PDF link to the corresponding implementations in [Certificates](../Certificates/).

| Sections | Argument |
|---|---|
| 1–2 | The three tetrahedral orbits, all seventeen products, the local uniqueness estimate and the reference contact graph |
| 3–4 | Stationarity, separation, planarity, incidence, covering and the passage to a 4-connected triangulation |
| 5–6 | The rank-three comparison and the two branches of the graph census |
| 7 | Labelled moments, four-point compatibility and the reduction to two markings |
| 8 | The last ten strict lower bounds and coverage of their closed intervals |
| 9 | Verification assumptions and how to reproduce the comparisons |

## Building the paper

Use pdfLaTeX with the AMS classes, Latin Modern, geometry, microtype, mathtools, booktabs, xcolor and hyperref. Run twice for cross-references.

```bash
cd AnalyticArguments
pdflatex -halt-on-error -no-shell-escape analytic_arguments.tex
pdflatex -halt-on-error -no-shell-escape analytic_arguments.tex
```

The energy uses unordered pairs. All graph labels are zero-based. The graph6 stream index refers to a particular triangulation, while a marking identifies which of its edges were inserted into the contact graph. This distinction matters for the final exclusions.
