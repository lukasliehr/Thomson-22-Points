# Continuing the Thomson proof for 22 points

**16 December 2026. Four completed meshes remain open.** Use the [new proof](continuation/README.md), [energy ledger](continuation/ledger.tsv), [exact restrictions](continuation/restrictions.json) and [orbit counts](continuation/markings.tsv). The [compressed work list](continuation/orbits.tsv.xz) contains one representative of each of the 46,221 surviving marking orbits. Read it with `xz -dc continuation/orbits.tsv.xz`. The [previous handoff](finish9/handoff-original.md) describes the earlier search. No running job or prior chat is required.

## Goal

For $E=\sum_{i<j}(2-2x_i\cdot x_j)^{-1/2}$, a global minimizer is stationary with $E\le E(P)<U=185.28753615$. The [tetrahedral candidate](local/LOCAL.md), [its contact graph](candidate/README.md), [the candidate triangulation](third/reference/README.md) and [the all-contact branch](fourth/later/README.md) are settled. The present bounds are $185.26743849154<E_{22}<185.28753614931$.

Any noncongruent global minimum has one to six inserted diagonals in a [completion](maps/GEOMETRY.md) on one of **262, 264, 455, 12279**. IDs in [weak.txt](continuation/weak.txt) are zero-based in [the original weak list](families/weak-open.g6). A row represents every allowed nonempty weak set on its mesh. The contact threshold is $.475$. A diagonal change in the [common template](continuation/switches.tsv) describes a different triangulation. It does not identify which edges were inserted.

To finish, contradict all these branches at $U$, or prove that their low-energy stationary configurations are covered by a rigorous uniqueness argument. A threshold split must cover the boundary. Graph automorphisms act on the configuration and all flags simultaneously. No symmetry of a configuration is assumed.

## Working on Worldstream

The project root is `~/thomson22_route`. This continuation used `~/thomson22_route/continue-P834GihY` and separate proposal directories. Work in a fresh directory for a new run. Send the files from the repository root using the local alias.

```bash
set -euo pipefail
dest=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson22_route/continue-XXXXXXXX"')
rsync -a --exclude=.git --exclude=/scratch --exclude=/runs ./ "worldstream:$dest/"
ssh -o BatchMode=yes worldstream "cd '$dest' && export PATH=\$HOME/N16/env/py/bin:\$PATH && JOBS=5 bash replay.sh --four"
```

All compilation and proof arithmetic in this continuation ran on Worldstream. Keep assertions on, use one BLAS thread per worker, and check memory on the shared machine. See [runtime packages](requirements.txt) and [search dependencies](requirements-search.txt). Keep bulky trials in `scratch/` and save only checked witnesses and their provenance. The proof target is a compact calculation, with an aspirational one-day budget. No such discovery-time guarantee is known.

## Replay depths

From the repository root on Worldstream, first set `export PATH="$HOME/N16/env/py/bin:$PATH"`. Check `sha256sum --quiet -c INPUTS.sha256` for the older inputs and `sha256sum --quiet -c CONTINUATION.sha256` for this stage. File hashes alone do not prove the energy bounds.

| Command | Starting assumption |
|---|---|
| `bash replay.sh --inventory` | File and graph checks only |
| `JOBS=5 bash replay.sh --four` | Nine weak families and zero all-contact cases |
| `JOBS=5 bash replay.sh --delta` | 36 weak families and zero all-contact cases |
| `JOBS=6 bash replay.sh --new` | 160 weak families and four strong cases |
| `JOBS=6 bash replay.sh --checkpoint` | 16,060 weak families and 62 strong cases |
| `JOBS=6 bash replay.sh --full` | Regenerate the census and run the complete route |
| `bash check.sh --local` | Separate check of the candidate and the local and contact-graph implications |

The last line of a successful arithmetic continuation is `PASS 4 weak, 0 all-contact. Open weak IDs 262 264 455 12279`. Earlier scripts report their historical intermediate counts. Never add overlapping search results. The new partition is $160=124+27+5+4$. The [earlier verification record](finish9/records/README.md) describes the stages behind the nine-family handoff.

## Where to resume

1. **Start with 455 for further exclusions.** It has the highest surviving certified floor and a single vertex of completed degree four. Its spokes are strong, at most two link edges are weak and there are at least two insertions somewhere on the mesh. Try separate covers for zero, one and two missing link edges, using the graph group only when it preserves the branch. A label-specific split may require restricting the averaging group. Alternatively start from the 27 single-insertion orbits across the other three meshes.
2. **Use 264 to measure improvements in the global lower bound.** The degree-eight test on the reduced set gives the current limiting floor. For the other two degree-five/six meshes, 262 and 12279, at least one of the four distinguished diagonals must be a true contact. Use the [actual lists](continuation/restrictions.json), since the counts refer to the original graph labelling.
3. **Exploit the force inverse.** The [37-product theorem](continuation/FORCES.md) gives a common reconstruction for the residual meshes. One can enclose the two unknown vectors by bounding the residual of the fixed-point map. Apply the unused equation at point 20 before checking the other forces. The earlier inverse norm and ellipsoid in [CHART.md](fourth/CHART.md) use a different list of measurements.
4. **For new labelled inequalities**, see [the search commands](continuation/SEARCH.md). Recompute the exact comparisons on every prerequisite before adding any new contact or count restriction. The runner compares generated data with the committed files. To intentionally update the counts in a separate trial tree, use `python3 -B continuation/replay.py --record` after adding checked certificates and updating the expected partition. A change to the set of whole meshes also requires updating the structural checks and documentation.
