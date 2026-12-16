# A stress test on the second numerical structure

The 400-start numerical study on Worldstream found a second energy near $185.30795160078$. The [trial coordinates](../finish/second-start.txt) and graph comparison in [remaining.py](../finish/remaining.py) identify its graph at zero-based row 47 of the 63 [remaining all-contact graphs](../sieve/strong.g6). The graph has 20 automorphisms. An assumed or observed stationary point is unnecessary for the exclusion.

Under the **all-contact** hypothesis, [verify.py](verify.py) reconstructs the rational domains from the graph using the same product bounds as the [all-contact sieve](../sieve/README.md). [case-47.xz](case-47.xz) is a single degree-eight labelled three-point witness for the whole graph. The proposal used graph symmetry. The checker expands every label and verifies all intervals, and checks that every added potential coefficient is zero. It applies the same ordinary sum-of-squares calculation used by [the candidate comparison](../candidate/README.md). No symmetry is imposed on the realization. The verified lower bound is
$$
 E\ge 185.289941212446533579>185.287536150 .
$$
This removes the row and produces [62 remaining complete graphs](strong.g6). The energy gap of $0.02041545$ seen in the numerical study is **not** a proved gap between competing stationary points. The rigorous slack of this comparison over the ceiling is greater than $.00240506$.

Run `python3 -B endgame/verify.py` from the root to check the witness, the input digest, and the precise list left after removal. A weak assignment on this same completed graph belongs to the separate [family computation](../families/README.md).
