# More all-contact exclusions after the sealed snapshot

This folder is an extension of the four-row snapshot, so the existing stream and its digest remain unchanged. The additional labelled comparisons use the [same angle-support checker](../angle_sos.py). They are evaluated on original zero-based rows of [endgame/strong.g6](../../../endgame/strong.g6).

| Row | Degree | Legendre through | Lower bound |
|---:|---:|---:|---:|
| 0 | 6 | 14 | 185.291506405647865348 |
| 10 | 4 | 14 | 185.287784119952659782 |
| 11 | 6 | 14 | 185.288161580180917752 |

Run from the root to replay the snapshot and these additional inequalities, then write the extended residual separately.

```bash
python3 -B next/strong/verify.py --additional next/strong/additional --out updated-strong.g6
```

The three witnesses reduce the all-contact list to row 2. They concern only the full contact graph.
