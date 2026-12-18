# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the strategy, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof starts from an arbitrary global minimizer and uses two facts about it: its energy does
not exceed the energy of the candidate, and it is in equilibrium. Step by step it derives that the
graph of the close pairs of the minimizer is the graph of the candidate, and then that the
minimizer lies in a small neighbourhood of the candidate, where a quadratic estimate gives
uniqueness.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean): the
  candidate $X(s)$ with its twenty-two labelled points, the parameter $s$ with 104 decimal places,
  the minimal energy with 100 decimal places, the symmetry group and the faces.
* Section 2 describes the whole proof in eleven steps, explains what a certificate is, names the
  reference proof, an earlier computer-assisted proof that does not use Lean, and lists the
  constants.
* Section 3 treats the candidate: the energy of the family $X(t)$ as a sum of seventeen terms,
  the unique critical parameter in $[0.1996, 0.1998]$, and the equations of equilibrium. It also
  proves that a minimizer exists and is in equilibrium.
* Section 4 proves uniqueness near the candidate: a configuration whose 231 inner products differ
  from those of the candidate by at most $0.056727$ in the Euclidean norm, and whose energy is not
  larger, is congruent to it. The proof aligns the two configurations by an orthogonal map and
  uses two quadratic forms of size 66.
* Section 5 contains the lower bounds for the energy that the certificates use: positive kernels
  of Legendre polynomials, squares in a tangent plane, the equations of equilibrium as additional
  identities, and the polynomial inequalities by which a bound is checked.
* Section 6 states the first properties of a minimizer: the inner products are below $0.795$,
  pairs in a middle range have common neighbours, arcs between close points do not cross, every
  point has between four and seven neighbours, and the caps around the points cover the sphere.
* Section 7 describes the contact graph, in which two points are joined if their inner product is
  at least $0.475$: it is connected, its faces are triangles and at most six quadrilaterals, and
  a diagonal in each quadrilateral completes it to a triangulation with 60 edges, the mesh.
* Section 8 sharpens the counts: at most three points have four or seven neighbours, the mesh has
  no vertex of degree above seven, and at most five of its edges are inserted diagonals.
* Section 9 enumerates the triangulations: every mesh arises from the octahedron by sixteen
  vertex splittings, and following the splittings inside Lean shows that the mesh is isomorphic to
  one of 1,570,068 graphs.
* Section 10 excludes graphs by bounds that use only the degrees and the numbers of common
  neighbours: a score, and a bound from the rank of the Gram matrix in two passes. A list of
  98,282 graphs remains.
* Section 11 excludes the case in which some edge of the mesh is an inserted diagonal.
* Section 12 treats the case in which all edges of the mesh are contacts and excludes every graph
  except the graph of the candidate.
* Section 13 treats the graph of the candidate: a bound with a quadratic penalty shows that the
  minimizer lies in the neighbourhood of Section 4.
* Section 14 assembles the proof of the theorem and describes the same steps in Lean.
* Section 15 determines the symmetry group and the faces of the convex hull of the candidate.
* Section 16 describes the Lean files, explains how a certificate is checked, lists the sixteen
  propositions that the analytic proof takes from the certificates with their Lean theorems
  (Table 2), and says which numbers of the note are theorems of Lean.
* Section 17 lists the points at which the Lean proof differs from the reference proof.

The note states the finite parts of the proof as certificates: for each it says what is asserted
and which Lean theorem contains it, and it describes the inequality that is checked. The sixteen
propositions are the fields of the structure `T22.Census.Certificates`; the derivation of the
theorem from the sixteen fields is in the module `T22.Analytic`, and the theorem
`T22.Census.verified` proves the fields. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
