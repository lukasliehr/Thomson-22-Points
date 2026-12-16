# Historical handoff at nine weak families

> The [current handoff](../README.md) supersedes this record.

**Checkpoint of 16 December 2026. Global optimality and uniqueness are open.** The current task is to exclude nine entire families of completed triangulations. The earlier solver and collection jobs have finished. The repository contains their accepted factors. No running process, earlier chat, solver state or external archive is needed to continue.

## Start here

1. Read [the nine cases and their common template](../finish9/README.md). `finish9/weak.txt` is the authoritative work list. Its IDs are **zero-based in [the original 16,060 rows](../families/weak-open.g6)**.
2. Run `bash replay.sh --inventory` from the root with Python assertions enabled. It checks the partition, the graph records and all template permutations using the standard library. Run `sha256sum --quiet -c INPUTS.sha256` for the other data files. The arithmetic replay is a separate step.
3. For the proof method read [the completion lemma](../maps/GEOMETRY.md), [labelled moments](../next/hybrid/README.md), [four-point forms](../third/FOUR.md) and [conditional angles](../third/CONDITIONAL.md). For new solver work start with [third/SEARCH.md](../third/SEARCH.md) and [the trial ledger](../finish9/attempts.tsv).
4. Prefer a small rigorous computer-assisted proof. Use Worldstream for compilation, with a target of under one day for the complete calculation. No one-day upper bound has been established. Lean formalization is outside the present goal.

## What remains to prove

Use unordered Coulomb energy on the unit sphere, with cutoff $U=185.28753615$. A global minimum exists, has energy at most the certified trial energy below $U$, and is stationary. A product at least $.475$ defines a contact. The [candidate](../local/LOCAL.md) is locally unique. The [60-contact case](../fourth/later/README.md) is closed. The [candidate triangulation](../third/reference/README.md) is also closed with any permissible missing contacts. No proof step assumes the true configuration has a symmetry of its graph.

A competing minimizer must therefore have 54 to 59 genuine contacts. Completing the quadrilaterals inserts between one and six weak diagonals. The remaining completed meshes are

```text
262  264  454  455  5997  10154  12272  12279  12280
```

For each of these, exclude **every admissible nonempty weak set** or reduce the corresponding configurations to the certified local theorem. A passing whole-family comparison proves one such exclusion. A split proof must cover every child, with valid boundary coverage. The earlier graph files are historical inputs. Keep these cases distinct.

* 264 is open only with an insertion. Its 60-contact case was strong row 2 and is settled.
* 10157 is the reference mesh and is settled, including the first occupied orbit $(0,5)$. The orbit certificate is deliberately stored in [third/reference](../third/reference/README.md). Moving it into `next/candidate` would change an earlier checkpoint.
* The final collector started from 59 rows. Its 50 exclusions overlap 23 already in the 36-row release. Only [27 rows](../finish9/closed.txt) are new relative to 36. The current partition is $160=124+27+9$. The independent older six-hour sweep used a different comparison. Its result of 159 remaining rows is superseded.
* The certified interval is $185.2555728023<E_{22}<185.28753615$. A lower bound below $U$ is useful evidence of progress and leaves a live case. Numerical dual values and solver exit status never remove a row.

## Working on Worldstream

From a local checkout, after committing any changes to be transferred, the following creates a separate project directory under the existing Worldstream project. The command sends the checked-out commit and leaves the historical runs intact. It does not forward Git credentials.

```bash
set -euo pipefail
dest=$(ssh worldstream 'mkdir -p "$HOME/thomson22_route" && mktemp -d "$HOME/thomson22_route/continue-XXXXXXXX"')
git archive HEAD | ssh worldstream "tar xf - -C '$dest'"
printf 'Worldstream directory %s\n' "$dest"
ssh worldstream "cd '$dest' && export PATH=\$HOME/N16/env/py/bin:\$PATH && JOBS=6 bash replay.sh --delta"
```

The existing environment uses Python 3.12.16, python-flint 0.8.0, gmpy2 2.3.2, NumPy 2.5.5, SciPy 1.18.1 and GCC/G++ 15.3.0. Use the same PATH in a remote shell. Keep assertions on and numerical libraries single-threaded per worker. [requirements.txt](../requirements.txt) contains the Python replay packages. [requirements-search.txt](../requirements-search.txt) adds SciPy for proposal search. The host is shared. Confirm available memory before increasing solver parallelism.

| Command from the `Certificates` directory | Starting assumption |
|---|---|
| `bash replay.sh --inventory` | File and graph checks only |
| `JOBS=6 bash replay.sh --delta` | 36 weak, zero strong. Checks 27 new exclusions and all nine lower bounds |
| `JOBS=6 bash replay.sh --new` | 160 weak and four strong |
| `JOBS=6 bash replay.sh --checkpoint` | 16,060 weak and 62 strong, before the post-census screens |
| `JOBS=6 bash replay.sh --full` | Includes the local and analytic prerequisites, pinned plantri enumeration and early screens |

The last two options compile code. Use a fresh Worldstream directory. The shorter entry point `bash check.sh --local` verifies the candidate parameter, the local basin and the all-contact implication on its graph. Intermediate scripts print their own residual counts. The current arithmetic entry point ends with **PASS 9 weak, 0 all-contact, 9 distinct**. Details and timings are in [the verification record](../finish9/records/README.md).

## Suggested first experiments

These are research directions. The original task prioritizes mathematical reductions over brute-force subdivision.

* **Try 454 first to test a stronger inequality cheaply.** The earlier degree-four trial missed the cutoff by about $.00279$. Row 12272 missed by about $.00301$. A degree-six test with all four conditional states and the spoke basis is a reasonable next comparison. If it succeeds on one row, measure the exact gain before applying it to the other.
* **Treat 264 and 12279 as diagnostics for the harder cases.** The numerical gap on 264 is still about $.0314$. On 12279, degree eight with `blend` took 2,610 seconds on the recorded worker and reached only $185.27128$. Raising degree across all nine has uncertain value. Use the [recorded trials](../finish9/attempts.tsv) to compare new work.
* **Exploit the six common diagonal positions.** All nine meshes and the reference have one relabelling with 54 shared edges and 28 common faces. In the [template](../finish9/template.tsv) only nine competing words remain. One possible joint comparison could place mass on those nine words, then condition the two incident face states at each changed diagonal. Word choice and contact weakness are different events. A separate prototype for conditioning both triangles of a four-label test is in [research/proposals](../research/README.md). Its new forms would need exact verification.
* For a geometric approach, the [coordinate proof](../fourth/CHART.md) reconstructs all positions from 41 products. Use its original labels for the certified inverse-norm and ellipsoid constants. The new [template order](../finish9/template.log) has different labels and parent pairs.

Run the following inside the new Worldstream directory for a single proposed experiment. The script compiles its two search libraries there. It writes accepted factors only in the output directory's `proofs/` subdirectory. Save the settings and retain logs even for a failed attempt.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
mkdir -p scratch
out=$(mktemp -d "$PWD/scratch/row454-XXXXXXXX")
D=6 PROFILE=spokes LOCAL=1 REDUCE=1 RIMS=1 GATES=1 RICH=A COMPOUND=2 LEVEL=2 JOBS=1 \
  bash third/run4.sh "$out" 454
if test -f "$out/proofs/454.xz"; then
  python3 -B finish9/check9.py --extend "$out/proofs"
else
  tail -n 10 "$out/logs/454.log"
fi
```

The extension checker accepts only row-numbered `.xz` files for the nine unresolved families and reports the verified set difference. It preserves the committed checkpoint. A new accepted inequality should be included with its new input and output lists, code, invocation and exact replay. If proposing new mathematical forms, update the arithmetic checker and document why the forms are necessary for the configurations under consideration. A solver change alone cannot justify a stronger theorem.

## Historical storage

The original remote project is `~/thomson22_route`. The checked follow-up was `third/followup/` with [collection log](../finish9/records/union.log). The numerical inputs for the last attempts were under `third/stage/Thomson22/`. The rechecks for this handoff were under `publish-handoff/`. These are provenance paths. Use the tracked Git files as the source for a new run. Avoid launching the historical collectors or the 160-row scheduler by default.

## Prompt for a new session

> Continue the rigorous Thomson $N=22$ computer-assisted proof from HANDOFF.md and finish9/README.md. Verify the nine-row inventory, preserve all checkpoint hashes, and focus on mathematical reductions and exact exclusions. Run compilations in a fresh project directory on Worldstream. Prioritize a small proof with a one-day compute target. Report numerical searches and rigorous exclusions separately. Do not start a Lean formalization.
