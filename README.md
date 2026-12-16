# The Thomson problem for 22 points

This repository gives a computer-assisted proof that the Coulomb energy of 22 points on the unit sphere has a unique minimizer up to rotations and relabelling. Its symmetry group is the full tetrahedral group. The convex hull has 22 vertices, 60 edges and 40 triangular faces.

[Analytic arguments (PDF)](AnalyticArguments/analytic_arguments.pdf) · [Proof and certificate links](AnalyticArguments/PROOF.md) · [Reproduce the calculation](Certificates/README.md) · [Verification record](Certificates/verification/README.md)

![The three orbits of the 22-point minimizer rotating about a threefold axis.](Visualization/thomson-22-minimizer.svg)

## The configuration

For distinct points $X=(x_0,\ldots,x_{21})$ of $S^2$, put

```math
E(X)=\sum_{0\le i<j\le21}\frac{1}{\lVert x_i-x_j\rVert}.
```

Define $P(s)$ by the following three orbits.

| Size | Points |
|---:|---|
| 6 | The positive and negative coordinate unit vectors |
| 4 | The vectors $(\pm1,\pm1,\pm1)/\sqrt{3}$ for which the three signs have product $+1$ |
| 12 | The signed permutations of $(1,1,s)/\sqrt{2+s^2}$ for which the three signs have product $-1$ |

Let $s_*$ be the unique critical point of $s\mapsto E(P(s))$ on $[0.1996,0.1998]$.

**Theorem.** Every configuration $X$ satisfies $E(X)\ge E(P(s_*))$. Equality holds exactly when a rotation and a permutation of the points take $X$ to $P(s_*)$.

```math
\begin{aligned}
s_* &= 0.19970166517668889656583961676107747066\ldots,\\
E(P(s_*)) &= 185.287536149307582043997206980445049436\ldots .
\end{aligned}
```

The [interval calculation](Certificates/local/LOCAL.md) encloses the parameter and the energy in intervals of widths $10^{-104}$ and $10^{-100}$, respectively. A [second calculation](Certificates/verification/reference_interval.py) groups the 231 unordered pairs by their seventeen distinct inner products and recovers the same decimal endpoints using only integers.

## How the proof works

A local estimate proves uniqueness near the proposed minimizer. The global argument joins pairs of points with inner product at least $0.475$. Every global minimizer gives a planar graph whose faces are triangles and quadrilaterals. Adding a suitable diagonal to each quadrilateral yields a triangulation with quantitative bounds on the edge lengths and face planes.

The geometric filters leave 62,083,314 unlabelled triangulations. Successive energy inequalities reduce all possible competitors to two ways of removing contacts from the minimizer's graph. Both are excluded by lower bounds strictly above $185.28753615$.

| Last cases | Comparisons | Least certified lower bound |
|---|---:|---:|
| [One inserted diagonal](Certificates/finish22/README.md) | 8 | 185.2876450505785061 |
| [Two inserted diagonals](Certificates/double22/README.md) | 2 | 185.2876871715395050 |

The margins apply to these restricted cases. Arbitrarily small perturbations of the minimizer can have arbitrarily small positive excess energy.

## Repository

| Directory | Contents |
|---|---|
| [AnalyticArguments](AnalyticArguments/) | The theorem, geometric reductions, certificate arguments and TeX source |
| [Certificates](Certificates/) | Stored witnesses, arithmetic checkers, graph enumeration, replay instructions and audit logs |
| [Visualization](Visualization/) | The rotating minimizer above and its reproducible SVG generator |

## Verification

The [full replay on Worldstream](Certificates/verification/runs/full.log) completed on 16 December 2026 in 73 minutes and 41 seconds. All 678 screening batches reproduced the retained graphs byte for byte. A second implementation checked the ten final inequalities. The [verification record](Certificates/verification/README.md) describes the checks and the trusted dependencies, including the bundled plantri 5.8 generator. Independent mathematical and implementation review is welcome.

From the repository root, with the [dependencies](Certificates/README.md#environment) installed, use the following commands for a quick check.

```bash
bash replay.sh --inventory
JOBS=4 bash replay.sh --last
JOBS=4 bash replay.sh --direct
```

The last two commands assume the [two-marking reduction](Certificates/sparse22/TWO.md). Use `bash replay.sh --full` for the whole argument, including graph generation. See [replay depths](Certificates/README.md#replay-depths) for the other starting points.

Related solutions for [15 points](https://github.com/lukasliehr/Thomson-15-Points) and [16 points](https://github.com/lukasliehr/Thomson-16-Points) use several of the same analytic ideas. The [source notes](AnalyticArguments/SOURCES.md) describe the connections.
