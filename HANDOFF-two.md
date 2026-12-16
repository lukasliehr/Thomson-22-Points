# Continuing the 22-point proof

**16 December 2026. One weak mesh remains, with no all-contact competitors.** The current task is to exclude every case in [open.tsv](sparse22/open.tsv) at $U=185.28753615$, or to prove uniqueness by a separate argument. The relevant results are the [two-cell theorem](sparse22/TWO.md), [strict comparisons](sparse22/cover.tsv) and [remaining lower bounds](sparse22/bounds.tsv). For the underlying incidence arguments see the [four-cell proof](sparse22/README.md).

The energy is $E=\sum_{i<j}(2-2x_i\cdot x_j)^{-1/2}$ on the unit sphere. The known bounds are $185.28408950788<E_{22}<185.28753614931$. The [tetrahedral candidate](local/LOCAL.md), [its contact graph](candidate/README.md), [its weak completions](third/reference/README.md) and [the all-contact branch](fourth/later/README.md) are settled. The global problem remains open.

## State of the proof

All IDs are zero-based in the [original weak stream](families/weak-open.g6). The [remaining stream](sparse22/open.g6) consists of original row 264. A marking is the nonempty set $W$ of diagonals inserted in the true threshold graph to get that mesh. The contact threshold is $.475$, with equality on the contact side. A contact uses product in $[.475,.795)$ and an inserted edge uses $[.334978,.475)$. Strict inequalities can be relaxed to closed intervals in lower bounds.

Put $A=(3,11)$ and $B=(8,15)$. The only remaining possibilities are $W=\{B\}$ and $W=\{A,B\}$. In the first the contact graph has the [58 guaranteed contacts](sparse22/common58.txt) and $A$. In the second it has exactly those 58 contacts. In these labels the reference has the same 58 contacts, $A$ and $(7,16)$. The two diagonal choices in an empty cell cannot be interchanged in the energy proof. The alternate completion of an empty cell has already been excluded, so any actual inserted diagonal would have to satisfy strict supporting-plane inequalities.

Use [two.tsv](sparse22/two.tsv) for the residual representatives and [placement.tsv](sparse22/placement.tsv) for the inverse. Start with $(0,2)$, measure the two products at each of the first sixteen steps and use the forces at $1,10,12,15$. Alternatively take all twenty steps to reconstruct directly from 41 true contacts. The earlier charts use different ordered measurements. The [distance proof](sparse22/TWO.md#distance-from-the-candidate) applies to these labels.

## Working on Worldstream

The project root is `~/thomson22_route`. The search directory for this stage was `math-vdYa1fKz`, with trial iterates in its `scratch/` directory. The clean verification directory was `verify-small-ZYCF5r9W`. The stored proof is self-contained relative to the preceding checkpoint files. New proposals can use a separate working directory.

```bash
set -euo pipefail
dest=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson22_route/continue-XXXXXXXX"')
rsync -a --exclude=.git --exclude=/scratch --exclude=/runs ./ "worldstream:$dest/"
ssh -o BatchMode=yes worldstream "cd '$dest' && export PATH=\$HOME/N16/env/py/bin:\$PATH && JOBS=6 bash replay.sh --tail"
```

All compilation and proof arithmetic in this continuation ran on Worldstream. Use one BLAS thread per worker, the [replay dependencies](requirements.txt) and for proposal searches the [additional dependencies](requirements-search.txt). Keep assertions enabled.

## Replay depths

Set `export PATH="$HOME/N16/env/py/bin:$PATH"` in the project directory on Worldstream. The shell entry points run from the project root.

| Command | Scope and starting assumption |
|---|---|
| `bash replay.sh --inventory` | Check the three manifests and graph data only |
| `JOBS=6 bash replay.sh --shape` | From four meshes, prove the earlier 56-contact theorem using 42 comparisons |
| `JOBS=6 bash replay.sh --core` | From four meshes, verify all strict exclusions and the final common graph |
| `JOBS=6 bash replay.sh --tail` | Same as core plus exact energy floors on every open marking |
| `JOBS=6 bash replay.sh --nine` | From nine weak meshes and zero all-contact cases, omit superseded comparisons |
| `JOBS=6 bash replay.sh --delta` | From 36 weak meshes and zero all-contact cases |
| `JOBS=6 bash replay.sh --new` | From 160 weak meshes and four all-contact cases |
| `JOBS=6 bash replay.sh --checkpoint` | From 16,060 weak meshes and 62 all-contact cases |
| `JOBS=6 bash replay.sh --full` | Rebuild the original plantri census and run the complete elimination route |
| `bash replay.sh --33` | Check the 33-contact geometry and four-omission force inequality |
| `bash replay.sh --35` | Check the optional earlier three-omission theorem |
| `bash replay.sh --distance` | Verify the small-circle and contact-star inequalities |
| `bash check.sh --local` | Candidate root, symmetries, local basin and contact-graph comparison |
| `bash replay.sh --four` | Reproduce the historical nine-to-four proof |

The inverse and distance tests are independent consequences of the reduction. They can be skipped when verifying the energy statements. Historical checks print their own intermediate counts. The current [verification record](sparse22/VERIFICATION.md) gives details. The previous root files survive unchanged as [README-four.md](README-four.md), [HANDOFF-four.md](HANDOFF-four.md) and [replay-four.sh](replay-four.sh). Their three paths in `CONTINUATION.sha256` were adjusted accordingly. All digests in that manifest are unchanged.

## Research directions

1. **Use the individual floors.** The limiting case is $W=\{B\}$, with [floor](sparse22/bounds.tsv) $185.2840895078812939$ at degree ten. The pair case has floor $185.2858289003518817$ at degree eight. Preserve the exact marking. Every other edge of the mesh is a contact. The remaining graph symmetry may be used for averaging only if the hypotheses being averaged are invariant. The [exact-state identity](sparse22/TWO.md#eliminating-the-last-singleton-outside-the-reference-graph) also permits removing absent edge states at the proposal stage.
2. **Use the quadratic restrictions.** In the common labelling, every competitor must be outside the Gram ball specified in [TWO.md](sparse22/TWO.md). The six local angle tests also give necessary quadratic inequalities in contact products. Positive prices on these constraints could strengthen a moment comparison without subdividing a 41-dimensional box. Check the relaxation's moment estimates first to establish whether a cut can help.
3. **Use the measured contact chart for localization.** Any surviving tuple determines a point of the same 33-measurement chart. The four omitted points are unique at equilibrium. The force residual bound can tighten an enclosure once a feasible trial is available. The [search notes](sparse22/SEARCH.md) explain the last labelled proposals.

Older instructions to work on 455, 262 or 12279 refer to previous checkpoints. A new accepted inequality can be added in a trial copy, followed by `python3 -Bu sparse22/replay.py --record` to regenerate the ledgers. Reconcile all open cases, energy floors and checksums before publishing an updated proof.
