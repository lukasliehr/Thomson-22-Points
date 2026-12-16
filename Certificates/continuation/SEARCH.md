# Generating new inequalities

The exact [replay](replay.py) is independent of every optimizer. All computations here used the existing Worldstream project and one BLAS thread per worker. The original source tree was the GitHub handoff extraction at `~/thomson22_route/publish-handoff/github-QXGDIN5X`. Its `INPUTS.sha256`, graphs and arithmetic were checked before the continuation. The trial directory was `~/thomson22_route/continue-P834GihY`. The two independent searches used separate directories under the same project. All accepted data needed for verification are included.

## Whole families

From the `Certificates` directory in a fresh Worldstream directory use

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
mkdir -p scratch
D=6 PROFILE=spokes LOCAL=1 REDUCE=1 RIMS=1 GATES=1 RICH=A COMPOUND=2 LEVEL=2 JOBS=2 \
  bash third/run4.sh "$PWD/scratch/base" 454 12272
D=6 BITS=27 OUT="$PWD/scratch/two" bash geometry/run.sh 12280
```

See the [joint proposal instructions](../geometry/README.md#computation) for 5997 and 10154. Accepted comparisons on 454 and 12272 used 23 and 31 fractional bits, respectively. See [the logs](logs) for numerical trajectories. The 12279 floor draws on the stored degree-eight `blend` search at [the old checkpoint](../finish9/attempts/resolve/eight/logs/12279.log). The raw best iterate, from Worldstream's `third/stage/Thomson22/resolve/eight/job12279.npy` under the project, was exported with 30 bits and rechecked with [low.py](../third/low.py). The archived numerical file is unnecessary for replay.

## Restricted comparisons

The [initial contact ledger](../equilibrium/ledger.tsv) gives the prerequisites. For each later numerical calculation the [settings table](settings.tsv) gives its row, degree, bits, original orbit indices, count requirement and output. A dash means that the field is omitted. For example, to test whether all four distinguished diagonals can be weak on 12279, run

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OUT="$PWD/scratch/trial"
D=8 BITS=28 PRIOR=4,6,7,8,10,14 GE=4:5 bash continuation/search.sh 12279 trial
python3 -B continuation/restricted.py "$OUT/trial.qx"
```

Here `5` is the index of the orbit with representative $(0,6)$ in the original sorted weak-eligible orbit representatives. Its multiplicity is four. `GE=4:5` assumes that at least four members of the orbit are weak. `GE=1:3,7,17` would assume at least one weak edge in the union of three orbits. `LE` reverses the inequality. The numerical count is relaxed by $.00001$. The exact reader always uses the specified integer. For a floor proposal without a count test, omit both fields and set `FLOOR=1`. Re-export a saved polished iterate with `REUSE=1` and the same output directory, tag and model settings. An exported file becomes evidence only after a successful exact check.

The [proposal code](search.py) drops all triples with at most one mesh edge during search. In the spoke profile the root matrices need two incident edges, and each triple in a patch on two adjacent faces contains at least two mesh edges. Every omitted nonfacial triple has eight ordinary tests. The exporter inserts eight empty factors in its original place. Even a poor numerical guess leaves a sound exact test. Input matrices are rebuilt with their full degrees, graph and incidence weights.

For a new restriction, let `known` contain just the established edge representatives. Check each declared prior as a subset and keep the original sorted numbering when a mask grows. The stored count tests in this directory require only the initial cuts from `equilibrium/`. In a future extension using a newly proved contact as a prerequisite, add the new files to the replay in dependency order. For a generic trial on a smaller interval where prior settings have changed, rerun the model. Old factors need not provide a useful contraction on different intervals.

## What was measured

On row 12279, disintegrating the harmonic matrices over a single weak edge gave a numerical bound near $185.2604$. Extending the one-variable degree on local four-label matrices gave about $185.2600$. Both remained well short of the trial ceiling. The [conditional patch](../geometry/README.md) with degree-six triples reached about $185.2676$. Discarding triples with fewer than two mesh edges at degree four changed the joint proposal by less than $.0001$ in the diagnostic on this mesh. This motivated the much smaller sparse searches.

On 455 the separate degree-six tests for $(0,1)$ forced strong and forced weak both fell short. Requiring at least three weak edges in the link of vertex 2 came within $.0009$ at degree six and passed at degree eight. Conversely the degree-six tests on 12279 restricted to one insertion or to six insertions each gave only about $185.274$. The resulting work list retains every count except where explicitly excluded. Timings on a shared server depend on contention. The exploratory values help choose experiments. Only the rational replays establish an inequality.

## Integrity checks

The [rejection tests](test_rejections.py) cover missing prerequisites, archive damage, an invalid count price, an invalid target, a repeated orbit and a zeroed multiplier in a correctly re-encoded certificate. Run `python3 -B continuation/test_rejections.py` to reproduce the [test log](logs/negative.log). The altered files are created in temporary storage. The standalone `python3 -B continuation/settings.py` checks that all restricted proposal settings match the stored factors.
