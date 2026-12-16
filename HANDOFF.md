# Replaying the 22-point argument

The [main proof](PROOF.md) reduces global optimality and uniqueness to the recorded earlier stages and ten new box comparisons. Both previously open markings on mesh 264 are now excluded. The [verification record](finish22/VERIFICATION.md) states what was rerun and what is inherited.

## Worldstream

Use the local SSH alias `worldstream`. The project root is `~/thomson22_route`. The last searches and staged checks used `finish-two-ikAcRWDV` and separate directories including `recheck22-grSoqOwD`. The proof uses only distributed inputs. Solver checkpoints and trial logs are unnecessary for acceptance.

For a new replay, use a fresh directory, for example

```bash
set -euo pipefail
dest=$(ssh -o BatchMode=yes worldstream 'mktemp -d "$HOME/thomson22_route/replay-XXXXXXXX"')
rsync -a --exclude=.git --exclude=/scratch --exclude=/runs ./ "worldstream:$dest/"
ssh -o BatchMode=yes worldstream "cd '$dest' && export PATH=\$HOME/N16/env/py/bin:\$PATH && bash replay.sh --inventory && JOBS=4 bash replay.sh --last"
```

Preserve the bundled `maps/plantri58.tar.gz`. The full calculation uses [Python dependencies](requirements.txt), little-endian Linux, Bash, GNU core utilities, GCC, a C++20 compiler supporting signed 128-bit integers, LAPACK and BLAS. Leave Python assertions enabled. Use at least 7 GB temporary space for the full graph route. The [additional numerical packages](requirements-search.txt) are used for proposing new factors. The exact readers for the last cases need no optimizer.

## Replay depths

In the project directory on Worldstream set `export PATH="$HOME/N16/env/py/bin:$PATH"`. Use `JOBS` for the worker count. Older scripts will print their historical unresolved counts before subsequent checks process those same lists.

| Command | Starting assumption and scope |
|---|---|
| `bash replay.sh --inventory` | Check file digests, graph actions and cut metadata. No energy comparison |
| `bash replay.sh --last` | Assume the previous two-marking reduction. Verify the reference spectrum and close both cases |
| `bash replay.sh --direct` | Check the same ten boxes with the separate exact state algebra and the explicit cover |
| `bash replay.sh --tail` | Start with the four meshes and their proved restrictions. Check all remaining exclusions |
| `bash replay.sh --nine` | Start with nine weak meshes and zero all-contact competitors |
| `bash replay.sh --delta` | Start with 36 weak meshes and zero all-contact competitors |
| `bash replay.sh --new` | Start with 160 weak meshes and four all-contact cases |
| `bash replay.sh --checkpoint` | Start with 16,060 weak meshes and 62 all-contact cases |
| `bash replay.sh --full` | Regenerate the census and run the entire route from the analytic prerequisites |
| `bash check.sh` | Check the local and contact-graph results, geometric prerequisites and spectral supports |
| `bash replay.sh --cell` | Optional local proof around the nearly coplanar center |
| `bash replay.sh --33` | Optional 33-contact inverse on the previous reduction |
| `bash replay.sh --distance` | Optional small-circle and contact-star inequalities |
| `bash replay.sh --two` | Reproduce the historical two-marking checkpoint and its energy floors |

The longer routes apply the strict comparisons needed from each stage. The old floors on cases later excluded, the alternative inverse constructions and the optional center comparison are outside the necessary route. Even the endpoint ties are included in the box checks. The final printed line names the starting assumption. Only the complete route includes all earlier graph screens.

## Files and provenance

The [one-insertion ledger](finish22/ledger.tsv) lists cuts in thousandths. Each entry is `vertex-vertex-lower-upper`. The [cell table](finish22/cells.tsv) lists a verified box image containing each elementary cell. The [two-insertion verifier](double22/verify.py) requires exactly the closed halves meeting at $.550$. In each branch the hypothetical marking is the full list of inserted edges.

The prior root documents and replay remain available as [README-two.md](README-two.md), [HANDOFF-two.md](HANDOFF-two.md) and [replay-two.sh](replay-two.sh). Their three paths in `SPARSE.sha256` were adjusted without changing any of its stored digests. The previous manifests `INPUTS.sha256` and `CONTINUATION.sha256` are unchanged. `FINAL.sha256` covers the new files and the adjusted manifest.

For further review, prioritize an uninterrupted full replay from a clean distribution and an independent audit of the analytic reductions and trusted enumeration. The final numerical search need not be repeated in order to check the stored integer witnesses.
