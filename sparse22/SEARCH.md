# Numerical proposals for a labelled marking

The proof reads only the stored dyadic factors, the prerequisite restrictions, the underlying graph data and the exact or interval checks described in [VERIFICATION.md](VERIFICATION.md). These instructions are for trying stronger bounds.

On Worldstream, start in the project root and set the environment in the [handoff](../HANDOFF.md). Use one BLAS thread per worker. The search needs the [extra packages](../requirements-search.txt). Keep each trial's files in a clean output directory. The driver compiles the numerical C++ kernels there.

## Exact choice of the insertion set

The proposal reads the four-family contact list in the original labels. For 264, the following shell function builds the complement of the requested weak set among edges that were eligible at that checkpoint. Use the actual cases in [open.tsv](open.tsv).

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
mkdir -p scratch
export OUT=$(mktemp -d "$PWD/scratch/trial-XXXXXXXX")
export SCRIPT=fixed EXACT_STATES=1
propose_marking() {
    local weak="$1" tag="$2" degree="$3" price="$4" relax=0
    if [[ "$weak" != *,* ]]; then relax=1; fi
    local ban
    ban=$(PYTHONPATH="$PWD/continuation" python3 -B - "$weak" <<'PY'
from structure import graph
import json,sys
strong=set(map(tuple,json.load(open('continuation/restrictions.json'))['264']['strong']))
W={tuple(map(int,e.split('-'))) for e in sys.argv[1].split(',')}
eligible=graph(264)-strong
assert W and W<=eligible
print(','.join(f'{a}-{b}' for a,b in sorted(eligible-W)))
PY
)
    BAN="$ban" REQ="$weak" RELAX_COUNT="$relax" PRICE="$price" D="$degree" BITS=40 \
        bash inequalities/probe.sh 264 "$tag"
}
propose_marking 8-15 oneD10 10 .35
```

If the numerical driver misses the target, it may exit with status 3 after writing the best iterate. A saved iterate can still supply an energy floor. Repeat the command with `REFINE=1 REFINE_STEPS=3` in the environment. This projects the dual using the stored iterate and writes a trial archive. To inspect an exact bound on this labelled hypothesis run

```bash
python3 -B - "$OUT/oneD10.qx" <<'PY'
from inequalities.check_fixed import f,lower
import sys
f.cut()
lower(sys.argv[1])
PY
```

The integer printed on the bound line is rounded down at scale $10^{16}$. The standalone check assumes the earlier contacts. A strict exclusion must pass `python3 -B inequalities/check_fixed.py "$OUT/oneD10.qx"` and the dependency and coverage checks in the main replay. The full fixed-label check accounts for all triples, including the zero factors for triples skipped by the numerical search.

## Improving the dual comparison

For one eligible edge the nonempty-set constraint and the upper bound on its mass force equality. During numerical fitting, `RELAX_COUNT=1` replaces the first scalar constraint by a constant and the exporter zeros its multiplier. The fixed-edge price is still present. The exact checker sees the original constraint at zero price.

To continue from a trial at a different price, keep the same weak, strong and optional mask sets, degree, profile and count setting. With the same `OUT`, set `START_FROM` to the old tag and `START_PRICE` to its original price. Use a new tag and a higher price. Both the old primal and dual arrays must be present. The all-strong face multiplier absorbs the increase as explained in [the proof](TWO.md). Use `SNAPSHOT=1` to retain intermediate iterates.

| Accepted comparison | Previous tag | Price change | Degree | Factor bits |
|---|---|---:|---:|---:|
| lift5 | exact5 | .10 to .18 | 6 | 40 |
| lift6 | exact6 | .10 to .17 | 6 | 40 |
| liftS on 12279 | single8 | .16 to .26 | 8 | 43 |

For orbit-invariant count constraints use the earlier [search driver](../continuation/SEARCH.md). For named edges and subgroup reduction see [the labelled method](../inequalities/README.md). The optional [global covariance](../inequalities/GLOBAL.md) and [third-order tensor](../inequalities/SPIN.md) comparisons produced an independent intermediate energy floor on 12279. The final route can skip this floor after closing that mesh.

## Reproducing the final change of bound

The [edge-state identity](TWO.md#eliminating-the-last-singleton-outside-the-reference-graph) requires a complete assignment. The checker verifies this condition whenever the flag `EXACT_STATES=1` was used for export. The effect of this option is entirely in the exact verifier. The numerical driver can retain the original problem.

The archived [singleton run](logs/leaf8.out) used weak edge $(3,11)$ alone on 264, degree eight, price $.42$, the relaxed count setting above and `SNAPSHOT=1`. Its checkpoint at iteration 82 provided the dual for [four correction iterations](logs/resc82.fit). The accepted file is [onlyA.qx](branches/onlyA.qx) with 44-bit factors. The default numerical merit function chose a different iterate. For experiments, save numbered copies of the rolling snapshot before later iterations overwrite it. A checkpoint's array named `z` can be saved as `$OUT/$tag.npy` and used with `REFINE=1 REFINE_STEPS=4` and the matching numerical options. No solver iterate is required for verification.

The remaining [one-insertion bound](bounds/oneD10.qx) uses price $.35$ with `RELAX_COUNT=1`. The [two-insertion bound](bounds/double8.qx) uses degree eight and price $.32$ with the usual count constraints. Both use three refinement steps and 40-bit factors. These two witnesses and onlyA were checked both with and without the exact-state deduction. The [comparison log](logs/states.log) shows the lower bounds for the same factors under the two charging rules.
