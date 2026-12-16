# Certificates for the Thomson problem with 22 points

The [proof](../AnalyticArguments/PROOF.md) explains how the comparisons fit together. This directory contains the arithmetic verifiers, graph streams, witness matrices and code for proposing new witnesses. The [verification record](verification/README.md) lists the runs and trust assumptions.

## Environment

Use a little-endian Linux system with Python 3.12, Bash, GNU core utilities, GCC, a C++20 compiler supporting signed 128-bit integers, LAPACK and BLAS. The full route uses at least 7 GB of temporary space. The ten final inequalities can be verified without a numerical optimizer.

From the **repository root** prepare the environment and check the files.

```bash
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r Certificates/requirements.txt
bash replay.sh --inventory
```

Keep assertions enabled. Use a fresh checkout for a long replay. The scripts build some shared libraries and unpack some streams in the working tree. The shell driver sets the BLAS thread count to one per worker. Adjust `JOBS` to fit the machine. Some earlier screening passes use floating point to find possible matrices, followed by separate integer tests to decide whether to discard each graph.

## Replay depths

All commands in the table work from the repository root or this directory. The earlier stage notes give their paths relative to `Certificates/`. The word “weak” in those notes refers to an inserted diagonal. An all-contact graph has no insertions.

| Command | Scope |
|---|---|
| `bash replay.sh --inventory` | File checksums, graph streams, recorded transcript, marking logic, cut metadata and boundary coverage. No new energy comparison |
| `JOBS=4 bash replay.sh --last` | Assume the two-marking reduction, verify the reference spectrum and close both cases |
| `JOBS=4 bash replay.sh --direct` | Check all ten final certificates with a second implementation |
| `JOBS=6 bash replay.sh --tail` | From four meshes and their verified restrictions to the final conclusion |
| `JOBS=6 bash replay.sh --nine` | From nine weak meshes and no all-contact competitors |
| `JOBS=6 bash replay.sh --delta` | From 36 weak meshes and no all-contact competitors |
| `JOBS=6 bash replay.sh --new` | From 160 weak meshes and four all-contact cases |
| `JOBS=6 bash replay.sh --checkpoint` | From the two post-census lists of 16,060 and 62 rows |
| `JOBS=6 bash replay.sh --full` | From the analytic prerequisites through the census, every screen and the final two covers |

Only `--full` includes the initial census and every graph screen. The default `--inventory` is a data audit. The numbers printed by historical stages describe the lists at those points of the computation. A run succeeds only if its command returns zero. In a long run the last line must report that both remaining markings are excluded.

## Ledger

| Stage | Files and arguments |
|---|---|
| Reference | [Parameter, symmetries and local comparison](local/LOCAL.md), [reference contact graph](candidate/README.md), [spectrum](finish22/spectrum.py) |
| Geometry | [Separation and crossings](structure/README.md), [degree and face bounds](degrees/README.md), [covering](hole/README.md), [geometric completion](maps/GEOMETRY.md) |
| Census | [plantri and its degree filter](maps/README.md), [rank-three comparison](spectral/README.md), [second pass](finish/README.md) |
| All contacts | [Labelled bounds](sieve/README.md), [exceptional graph](endgame/README.md), [remaining screens](next/strong/README.md), [last exclusion](fourth/later/README.md) |
| Nonempty insertions | [Prices](families/README.md), [stationary comparisons](next/global/README.md), [face charts](next/charts/README.md), [cuts](next/cells/README.md), [conditional moments](next/hybrid/README.md) |
| Four labels | [Positive forms](third/FOUR.md), [signed angle tests](third/CONDITIONAL.md), [reference completion](third/reference/README.md), [supplements](fourth/README.md), [nine-mesh checkpoint](finish9/README.md) |
| Reduction to two markings | [Contact exclusions](equilibrium/README.md), [joint triangles](geometry/README.md), [four meshes](continuation/README.md), [455](close455/README.md), [labelled restrictions](inequalities/README.md), [four cells](sparse22/README.md), [two cells](sparse22/TWO.md) |
| Last exclusions | [59 contacts](finish22/README.md), [58 contacts](double22/README.md), [second arithmetic implementation](finish22/direct.py), [separate coverage audit](verification/endgame.py) |

## Supplementary results

These are useful independently of the final proof. They can all be omitted from the main replay.

| Command | Result |
|---|---|
| `bash replay.sh --reference` | [Integer-only parameter, energy and reference graph check](verification/reference_interval.py) |
| `bash replay.sh --cell` | [Exclusion near a coplanar center](cell22/README.md) |
| `bash replay.sh --33` | [Recovery from 33 contact products](sparse22/TWO.md#thirty-three-actual-contact-measurements) |
| `bash replay.sh --35` | [Alternative reconstruction](inverse22/README.md) |
| `bash replay.sh --distance` | [Small-circle and local angle estimates](sparse22/TWO.md#distance-from-the-candidate) |
| `bash replay.sh --two` | Reproduce the older two-marking result with its separate energy floors |

## Replay on Worldstream

Activate the existing Python environment by setting `export PATH="$HOME/N16/env/py/bin:$PATH"`. Run commands through the SSH alias `worldstream` from the workstation. The full route is self-contained relative to this repository. It uses no files from an earlier session.

The [manifest](MANIFEST.sha256) covers the input files, code and included verification records. From `Certificates/` use `sha256sum --quiet -c MANIFEST.sha256`. Keep the bundled plantri tarball, including its original license and documentation. No prior solver state is needed. The optional [search dependencies](requirements-search.txt), [development programs](research/README.md) and [original plan](History/ROUTE.md) give the provenance of the comparisons.
