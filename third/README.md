# Four-point calculation at the 59-mesh checkpoint

> Historical checkpoint. The [handoff](../HANDOFF.md) records the completed searches and nine remaining cases.

See [the coordinate reduction](../fourth/README.md) for the later 47-mesh result.

**Global optimality and uniqueness are still open.** The current rigorous interval is
$$
 185.2503298473 < E_{22} < 185.28753615 .
$$
The new [absolute bound](BOUND.md) is optional for the graph exclusions. The tetrahedral candidate has energy $185.287536149307582043997\ldots$. Its [entire completed triangulation](reference/README.md) is now settled, including every possibility of missing contacts.

## Remaining proof obligations

Of the previous 160 weak families, 101 are excluded. [The remaining 59 mesh IDs](remaining.txt) are zero-based in the original [16,060-row input](../families/weak-open.g6). [The graph6 stream](remaining.g6) preserves that order. One all-contact row also remains, [row 2](../next/current-strong.txt) of the original 62, corresponding to mesh 264. It is already among the 59, so there are 59 distinct unresolved meshes. Of them, 46 have trivial automorphism group. A surviving mesh has not been proved realizable.

| Comparison | Input | Excluded | Left |
|---|---:|---:|---:|
| [Full-contact rows after the 160-mesh snapshot](../next/additional.log) | 2 | 1 | 1 |
| [Weak families, labelled moment comparisons](ledger.tsv) | 160 | 100 | 59 plus the reference |
| [Reference weak family](reference/replay.log) | 1 | 1 | 0 |

Of the 100 labelled tests, 99 use four-label matrices and 41 use the full four-state edge split. The triple degree is four on 93 rows, six on 5 and eight on 2. There are 63 accepted comparisons on asymmetric meshes. The smallest certified floor among them all is 185.2875618577255217. The reference result has a separate degree-twelve witness. Every accepted comparison includes the final coefficient losses in its strict test against $U=185.28753615$.

## Structural conclusion

Take the [specific completion](../maps/GEOMETRY.md) of any global minimizer at contact threshold $.475$. The following statements concern its **completed triangulation**, with any inserted diagonals counted as edges. They follow from the previous exhaustive reduction, the new strict exclusions and the [finite graph check](shape.log). A configuration already proved congruent to the candidate has twelve degree-five and ten degree-six vertices, so it satisfies the same conclusions.

* Every degree is in $\{4,5,6,7\}$. At most two vertices have a degree outside $\{5,6\}$. At most one vertex has degree seven.
* If degrees four and seven both occur, their vertices are unique and adjacent. A degree-four vertex has at most one degree-five neighbor, hence at least three neighbors of degree six or seven.
* If there are two degree-four vertices, their graph distance is **exactly three**, their closed neighborhoods are disjoint, and the maximum degree is six. Only original row 6678 remains of this type.
* For a degree-seven vertex with $m_j$ neighbors of degree $j$, the link satisfies $m_4\le1$ and $m_5+2m_4\ge5$.

Writing $n_j$ for degree counts, Euler's formula gives $n_5=12-2n_4+n_7$ and $n_6=10+n_4-2n_7$. Only five degree-count profiles remain. These restrictions do not assert that every weak edge is absent from the completion or that the original graph has the same degree counts. In particular a genuine degree-seven vertex has to remain degree seven after completion.

## Which inequalities made a difference

The [four-point derivation](FOUR.md) uses the two adjacent triangles across an edge, which together have four vertices. A $4\times4$ determinant vanishes identically. Testing the position Gram and the cross-product Gram against affine polynomials of all six distances is substantially stronger than using this scalar equation alone. The extra mixed moments can stay local to each four-label calculation. [Conditional angle bounds](CONDITIONAL.md) retain the weak-edge position, which also makes the Delaunay inequality available.

A second gain comes from using four edge distributions throughout the calculation. A mesh edge is weak or strong. In the latter case its two adjacent faces determine whether zero, one or two of the original common neighbors were lost. The first four moments of these events are tied to the face moments, and each event extends to its own degree-19 univariate moments. The same combined moments are used in the Coulomb minorant and the spherical harmonic forms. The [controlled tests on row 263](SEARCH.md#why-the-four-states-matter) show how the combination reaches a strict exclusion when the previous calculation missed by about .0455.

## Reproduction on Worldstream

Extract the complete archive. Alternatively, extract the update over the earlier compact or direct archive. Use the same root directory for both. Run the following in the extracted `Thomson22` directory with Python assertions enabled.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
JOBS=6 bash third/check.sh --new
```

The default `--new` option assumes the previous 160 weak and four strong rows have exhaustive coverage. It checks their digests, the three additional all-contact exclusions, and all later weak results. The [arithmetic replay](replay.log) starts from the same weak rows. `--checkpoint` also verifies the previous stages starting from 16,060 weak and 62 strong. `--full` includes the earlier census. For the separate interval above, after checking the exclusions run `bash third/absolute.sh`. The table builder and all compilations in the present work ran on Worldstream.

The transport encoding is [lossless](packing.log). The reader reconstructs the integer matrices and checks their canonical data digests before replay. No estimate made by the numerical optimizer is used to accept an exclusion. The calculation still relies on the earlier plantri enumeration, the arithmetic libraries, the geometric implications and the checker implementations. The verification record is by stages. No single uninterrupted run of all stages from graph generation is being claimed.

## What the timing says

[Measured proposal costs](SEARCH.md) support putting degree-four, spoke-only comparisons before the larger problems. On an asymmetric example the shared system fell from 11,355 columns for the larger profile to 4,940 for the spoke profile. The smaller solve took about 96 seconds through polishing. Both solutions passed. The first 24 asymmetric rows selected for small earlier energy gaps all passed the new test. This is a deliberately selected sample, so its success rate should not be extrapolated to all remaining rows.

The **one-day goal remains unproved**. The principal uncertainty is the necessary strength of a certificate on the hard tail. Rechecking the proofs found so far is much cheaper than discovering them. New computations are kept separate from this snapshot. The [live collection procedure](SEARCH.md#active-comparison-and-independent-collection) records additional results and checks them in the original row numbering.
