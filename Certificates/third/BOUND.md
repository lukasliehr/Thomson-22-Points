# An optional absolute energy bound

The [earlier global calculation](../next/global/README.md) already provides a separate rational lower bound on both branches of each of the 178 meshes at its last checkpoint. The worst was the reference completion. Once [all reference cases](reference/README.md) are settled, it no longer sets the global floor.

For a surviving mesh $T$ let $L_T$ denote its earlier bound, obtained from an integer lower bound on $(1+w)E-wU$ and division by $1+w>0$. This comparison does not require the presence of an insertion. The [four-point calculation](FOUR.md) can provide a second bound $M_T$. A proof of $M_T>U$ is unnecessary here. It suffices to improve $L_T$ on those few rows that determine the minimum.

The one inequality in the weak model which would preclude use with zero insertions is $\sum_e m_e-1\ge0$, with $m_e$ the probability of a weak edge. If its scalar Gram coefficient is $q$, replace the left side by $\sum_e m_e$. This changes only the constant of the certificate and decreases the lower bound by exactly $q$. All other forms remain necessary on both branches. The [floor evaluator](low.py) performs this correction and charges the absolute value of every residual coefficient, even without combining terms under triple stabilizers.

A global minimum is either the explicitly certified candidate or covered by one of the residual branches. Thus a lower bound is
$$
 \min\left(E(P),\ \min_{T\text{ still open}}\max(L_T,M_T)\right),
$$
with just $L_T$ when a supplemental certificate is absent. Any further verified exclusion can only raise this expression. The [replay](absolute.log) puts the minimum at original row 453 with value at least
$$
 \frac{445560700629807160817}{2405181685760000000}>185.2503298473.
$$
This floor is far below the energy of the candidate. A row is never discarded merely for having a lower bound above 185.25.

The absolute bound is independent of the search software. It assumes the coverage and all exclusions up to the displayed residual list. Run the following separately in the extracted project root on Worldstream. The script rebuilds the exact stationary polynomial tables before testing both sets of bounds.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
bash third/absolute.sh
```
