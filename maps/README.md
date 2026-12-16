# Coverage and graph files

Read [the geometric argument](GEOMETRY.md) first. It permits a search over **completed triangulations**, with no reverse deletion stage in the first pass. The input thresholds are fixed at $.475$ and $.795$. The separate planarity result at $.47$ is used only for the tighter intervals in the all-contact case.

## Generation

We use the standard unlabelled generator [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) with `-c4 -g 22`. Its distribution, including the license and guide, is supplied in [plantri58.tar.gz](plantri58.tar.gz). The generator is part of the trusted code for the census. This package has no independent second proof that the generator is exhaustive. A future short independent verifier could implement the octahedron splits in section 10 of the [18-point proof](../refs/T18/AnalyticArguments/PROOF.md). The degree filters are final-level filters. They cannot simply be applied to intermediate contracted maps.

The [filter](screen.c) retains only $D_i\le10$, $n_4\le5$ and $n_4+\sum(D_i-6)_+\le17$. The counts use both orientations as one object. Eight residue classes cover the whole run. [complete.sh](complete.sh) builds the pinned source with the filter, and [complete.txt](complete.txt) records the total and combined digest. [pass.sh](pass.sh) checks the digest and divides the ordered stream into disjoint consecutive pieces for the rank bound. Graphs have length 41 bytes including LF, with first byte 85 and 231 adjacency bits in graph6 order. The results are concatenated in that same order. No graph is dropped by a heuristic identification with another record.

[The preliminary census](count.sh) used a separate filter with five residues that counted every completed degree profile before the cap, emitted the maximum-degree-six subset and separately emitted the minimum-degree-five and maximum-degree-six subset. To check the preliminary counts after generating the five logs use `python3 -B totals.py`. The two restricted counts merely explain the size pressure. Neither extra degree hypothesis is assumed in the main enumeration.

## Files used by later stages

1. [pass.log](pass.log) accounts for all 62,083,314 records using one reusable [spectral certificate](../spectral/README.md). [residual.g6](residual.g6) contains the 114,763 unresolved records.
2. The [second comparison](../finish/README.md) keeps 98,282 mesh records and splits each according to whether any edge was inserted.
3. [The candidate check](../candidate/README.md) applies when all 60 edges are actual contacts and the graph is isomorphic to the reference. The other zero-insertion cases and all weak-edge cases have separate tests and lists.

The scripts [pilot.py](pilot.py) and [sample.sh](sample.sh) generate diagnostics only. A matching digest verifies file identity, not a mathematical inequality. Every full replay has to reconstruct the inequalities.
