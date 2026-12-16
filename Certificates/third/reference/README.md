# The candidate triangulation is completely settled

For a global minimum whose [completion](../../maps/GEOMETRY.md) is the candidate mesh, choose an isomorphism to [the candidate labels](../../local/graph.json). The [replay](replay.log) verifies the transfer of original weak row 10157, including the group of 24 permutations. This relabelling imposes no symmetry on the coordinates.

If all edges are genuine contacts, the [whole-graph comparison](../../candidate/README.md) puts the configuration inside the strict [local basin](../../local/LOCAL.md). Therefore it is congruent to the candidate.

Otherwise mark the first edge orbit containing an inserted diagonal. The [four partial-moment comparisons](../../next/candidate/README.md) use the indication of weakness in the same relabelling average as the coordinates. Each uses the fact that its marked orbit has at least one weak edge. Other edges of the orbit need not be weak. All later orbits remain free. The following numbers are certified lower bounds on the **energy of the entire configuration**, rounded down.

| First occupied orbit in candidate labels | Degree | Energy floor |
|---|---:|---:|
| [$(0,5)$](case1.xz) | 12 | 185.2875903398542513 |
| [$(1,14)$](../../next/candidate/case2.xz) | 10 | 185.2964017714770072 |
| [$(0,2)$](../../next/candidate/case3.xz) | 8 | 185.2878042158139328 |
| [$(1,20)$](../../next/candidate/case4.xz) | 6 | 185.2971940744537429 |

The least of these exceeds $185.28753615$ by more than $0.00005418$. Thus the weak branch is impossible on this triangulation. The separation is small enough that numerical convergence would be insufficient evidence.

The new first-orbit witness uses 873 positive blocks and 36,561 affine moment variables. The [earlier numerical run](resumed12.log) lost a positive pivot at step 28. After rescaling and resuming from the last checkpoint, the [stabilized search](stable12.log) passed that step. I saved [iterate 75](source.log) for a separate refinement. Before correction, charging all coefficient errors dropped the estimated lower bound below the cutoff. [One correction](fit.log) reduced the sum of absolute coefficient errors to about $7\cdot10^{-9}$. The final check uses only rational arithmetic with the exported dyadic factors, including every remaining coefficient error. A [second export](stable12.verify.log) of the main numerical run also passed. Only the earlier separately refined certificate is needed and included.

To rerun the four-case proof from the `Certificates` directory, use

```bash
python3 -B next/reference.py third/reference/case1.xz
```

The first-orbit file is kept here to preserve the input digest of the 160-mesh checkpoint. Adding a copy of it to the old candidate folder would change when that older replay removes the row.
