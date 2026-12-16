# The 22-point Thomson problem

**The final two cases have been excluded.** This project gives a staged computer-assisted proof that the tetrahedrally symmetric configuration below minimizes the Coulomb energy of 22 equal charges on the unit sphere, uniquely up to rotations and permutations.

**[Read the proof](PROOF.md)** · [Ten final comparisons](finish22/README.md) · [Verification record and assumptions](finish22/VERIFICATION.md) · [Replay instructions](HANDOFF.md)

For unordered pairs,
$$
E_{22}=\min_{x_i\in S^2}\sum_{i<j}\frac1{\|x_i-x_j\|}
      =185.287536149307582043997206980445049436\ldots .
$$

## The configuration

Take the six signed coordinate vectors, the four normalized sign vectors with positive sign product, and the twelve normalized signed permutations of $(1,1,s)$ with negative sign product. The parameter is the unique critical point of the energy in this family for $.1996\le s\le .1998$. It is
$$
s=0.199701665176688896565839616761\ldots .
$$
The [root and energy enclosures](local/local.log) have widths $10^{-104}$ and $10^{-100}$. A [second energy calculation](finish22/spectrum.py) uses the seventeen distinct products and their exact multiplicities. The configuration has 24 orthogonal symmetries.

## The last step

The [previous checkpoint](sparse22/TWO.md) left one completed mesh and two possible markings. Both were proper subgraphs of the reference contact graph at threshold $.475$. Fixing the marking lets each face use one state and each pair use one product interval. The last comparison needs only four split coordinates across both cases.

| Possible competitor | New inequalities | Smallest certified floor |
|---|---:|---:|
| [59 contacts](finish22/README.md) | 8 | 185.2876450505785061 |
| [58 contacts](double22/README.md) | 2 | 185.2876871715395050 |

Every floor exceeds $U=185.28753615>E_{22}$. The first cover uses an involution that swaps two pairs of contacts simultaneously. The second uses a single split at $.550$ and two projection matrices per vertex. A [second implementation](finish22/direct.py) also verifies all ten strict comparisons. The [local comparison at a change of diagonal](cell22/README.md) is a separate result and can be omitted from the global proof.

## Verification status

This is a computer-assisted argument with [explicit trust assumptions](finish22/VERIFICATION.md). The latest Worldstream work regenerated the filtered triangulation census, checked the analytic prerequisites, audited the recorded batch outputs, and replayed the arithmetic from the 16,060-weak and 62-all-contact checkpoint through the final exclusions. The large intermediate graph screens rely on the earlier recorded computations. A fresh, uninterrupted full run and independent mathematical review remain worthwhile.

On Worldstream, from the project root, the last two cases can be checked with

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
bash replay.sh --inventory
JOBS=4 bash replay.sh --last
JOBS=4 bash replay.sh --direct
```

See the [replay table](HANDOFF.md#replay-depths) for the starting hypothesis of each command, including the full route. Historical checkpoint documents and logs retain the open counts they had at the time. The previous [two-case summary](README-two.md), [four-mesh summary](README-four.md), [strategy](ROUTE.md) and [sources](SOURCES.md) give the provenance.
