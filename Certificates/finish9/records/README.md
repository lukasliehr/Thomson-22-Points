# Verification record for the handoff

The original collector [finished on Worldstream](union.log) on 16 December 2026. Its [archive checksum](followup.sha256) identifies the original remote `third/followup.tar.xz`. The repository contains the needed witnesses as individual packed files. It omits the redundant archive.

The following independent processes repeated arithmetic checks in new Worldstream directories on 16 December. This is a staged verification. The graph census was not regenerated during the handoff. Its [earlier record](../../verification/README.md) explains the plantri assumption and which stages were checked separately.

| Record | Work checked | Elapsed on the shared machine |
|---|---|---:|
| [Candidate and early post-census passes](through160.log) | `bash check.sh --local`, then `JOBS=5 bash next/check_all.sh --checkpoint` with both large stored witness streams | 51 s and 5 min 49 s |
| [160 through 36](through36.log) | `JOBS=6 bash fourth/latest.sh --new`, including all four reference orbits and the last all-contact case | 6 min 22 s |
| [New inequalities and lower bounds](new27.log) | `JOBS=6 python3 -B -u finish9/check9.py` | 1 min 35 s |
| [Repeat including the final template](delta.log) | `JOBS=6 bash replay.sh --delta` | 1 min 43 s |

The last two rows check the same inequalities. Do not count them twice. The first two rows also overlap on the three extra strong certificates. The older intermediate checks print stage-specific numbers. The final output of the combined route must agree with [the nine IDs](../weak.txt) and the empty strong stream. These timings do not predict the time to find the remaining inequalities.

The initial benchmark used the 36-row distribution with SHA-256 `8c6e3a2295665760d905a7fd370e17be3d3f909b3b547596b9bbac4b03d1c726`. For the earlier stages the stored [global factors](../../next/global/witness.xz) and [chart factors](../../next/charts/witness.xz) match the digests printed by their respective exact verifiers. Including them permits replay without the original optimization. The three closed-box forests are losslessly recovered from [small.xz](../../next/cells/small.xz). The arithmetic does not rely on the solver logs, trial scores or estimates of convergence.
