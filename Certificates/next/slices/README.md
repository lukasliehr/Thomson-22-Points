# Generating a product-cut proposal

Only [the reader](../cells/direct.py) and [the shared integer checker](../cells/smartcheck.cpp) accept these trees. The code here is optional. It needs the initial chart proposals on the missed rows and the exact tables. Run the compact regeneration from the package or use the global and chart generation scripts to recreate them.

In this directory run the following under the Python environment used for the replay.

```bash
cp ../global/poly.json .
bash compile.sh
mkdir -p probe
for j in {0..7}; do python3 -B run.py probe 109 0 "$j" 8 24 >"probe/p$j.out" & done
wait
bash all.sh
```

The first 24 shuffled cases use 109 search nodes. The rest use 151. Failure or any numerical instability simply leaves the row open. The stored trees are sufficient for checking the proof independent of the shuffling, timings and proposal-generation code.

A second numerical pass, `bash more.sh`, gives 12 shallow failures 401 nodes each. The command `python3 -B collect.py` combines successful trees in a search workspace, verifies every leaf from the original mesh and records a fresh residual stream. It replaces the product-cut files. Run it in a separate extraction when comparing with the archived pass.
