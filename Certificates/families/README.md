# A labelled inequality for all nonempty sets of added diagonals

Start with any graph from [the second pass](../finish/remaining.g6). Assume at least one of its edges was inserted in the [completion](../maps/GEOMETRY.md). The following comparison tests all allowable weak-edge patterns together. The central saving is to minimize independently over at most $2^{10}$ subsets at each vertex and over small lists at each pair. A successful bound covers the whole family, regardless of how many choices of up to six diagonals it contains.

Use `bash replay.sh` here after generating the second-pass records. The interval table is constructed from rational Legendre polynomials by [table.py](../sieve/table.py). The only acceptance code for a proposed set of factors and multipliers is [prices.cpp](prices.cpp) together with the rational table, input decoding and threshold test in [run.py](run.py). The L-BFGS search in [mix.cpp](mix.cpp) operates on a grid. Grid estimates have no role in the final threshold test.

## States

Let $T$ be the completed graph and $G$ its unknown contact subgraph. Write $a=.475$, $b=.795$, $l=.334978$. At vertex $i$ let $W_i\subset N_T(i)$ be those neighbors joined by weak edges, $r_i=|W_i|$, $d_i=D_i-r_i$ the true degree and $v_i=\mathbf1_{d_i\in\{4,7\}}$. The allowed stars obey

* $4\le d_i\le7$, $r_i\le d_i$, with $r_i\le3$ for $d_i=6$ and $r_i\le1$ for $d_i=7$.
* No neighbor of completed degree four lies in $W_i$. The set $W_i$ is independent in $T$, since all triangles are facial and at most one edge in a triangle can be weak.
* Globally $2\le\sum r_i\le12$ and $\sum v_i\le5$.

For a pair $i,j$, write $c=|N_T(i)\cap N_T(j)|$. A pair state specifies whether it is weak ($w=1$) or not ($w=0$), and how many of the $c$ common neighbors were lost ($h$). In a compatible assignment the number of common contacts is $u=c-h$.

1. For a strong edge $c=2$. Use $[a,b]$ when $h=0$, $[.515,b]$ when $h=1$, and $[.626,b]$ when $h=2$, by the [marked bounds](../structure/README.md).
2. A weak edge has $c=2$, $h=0$, and interval $[l,a]$, since its rim sides are strong. It cannot meet a vertex of completed degree four.
3. For a nonedge of $T$, take $0\le h\le c$. The upper endpoint is $.115$ for $u=0$, $.435$ for $u=1$, and $a$ otherwise. The lower endpoint is $-1$ if $c=0$. Otherwise it is
$$
 \max\left(\frac{2u a^2}{1+(u-1)b}-1,\ 
 \frac{2(ua+hl)^2}{c(1+(c-1)b)}-1\right).
$$
Dot $x_i+x_j$ with the sum of the $u$ surviving common neighbors, then with the sum of all $c$ original ones. Each retained path gives at least $2a$, every other path at least $2l$. Cauchy–Schwarz and the common pair ceiling $b$ prove the formula.

All interval endpoints may be included. The 70 possible interval indices use four edge types followed by $4+c(c+1)/2+h$ for nonedges.

## Cancelling the discrete unknowns

Let $Z_k=F_k^T F_k$ be the positive matrices of the [labelled Legendre bound](../sieve/README.md). Define
$$
 m_{ij}(w,h)=\min_{t\in I_{ij}(w,h)}
 \left[f(t)-2\sum_{k=1}^7 (Z_k)_{ij}P_k(t)\right].
$$
Use one arbitrary real coefficient $p_{ij}$ for each **directed** mesh edge and one $q_{ij}=q_{ji}$ for every pair. In the following expression omit $p$ on nonedges. Minimize independently over the pair states,
$$
 B_{ij}=\min_{w,h}\left[m_{ij}(w,h)-(p_{ij}+p_{ji})w-q_{ij}h\right].
$$
At a vertex $i$ let $L_i(W)$ be the set of unordered pairs of its mesh neighbors having at least one endpoint in $W$. Choose $A,B,C\ge0$, and put
$$
 S_i=\min_{W}\left[
 \sum_{j\in W}p_{ij}+\sum_{\{j,k\}\in L_i(W)}q_{jk}
 +A v_i+(C-B)r_i\right].
$$
Then the whole family satisfies
$$
 E\ge -\sum_k\operatorname{tr}Z_k+
 \sum_{i<j}B_{ij}+\sum_i S_i-5A+2B-12C .
$$
Indeed, specialize each minimum to the actual choices. Every directed price cancels. Each lost common neighbor of $j,k$ contributes once to $L_i$, including when both spokes are weak. The total price $h q_{jk}$ therefore cancels too. The global contribution is $A(\sum v_i-5)+B(2-\sum r_i)+C(\sum r_i-12)\le0$. The remaining inequality follows from spherical harmonic positivity. Allowing incompatible choices in the independent minima weakens this valid lower bound.

## Exact side

The ranks are $12,5,5,3,3,4,4$, with signed 16-bit factors in units $2^{-15}$. All prices use units $2^{-30}$ and have magnitude at most 16. The checker enumerates every subset of each mesh neighborhood and uses integer bit tests for the exclusions above. Raw pair minima use the same 32 chord subintervals, degree-15 Bernstein ratios, $2^{-26}$ rounding and negative-coefficient correction as in the direct comparison. The raw integer dot products fit signed 64 bits by the checked $2^{34}$ norm bound and $2^{28}$ table bound. A vertex contains at most 10 incident prices and 45 unordered neighbor prices. The star totals at scale $2^{30}$ fit signed 64 bits, while shifts into the common $2^{56}$ scale and the final total use signed 128 bits. The final bound is rounded down to units of $2^{-42}$ and tested strictly against $U$.

## How to subdivide a failed family

An extra binary restriction on a single edge is cheap to verify. In the strong child forbid its weak pair state and forbid the edge in both endpoint subsets. In the weak child keep only that state, enforce both endpoint memberships, and forbid any other weak edge on its two triangles. Use the stronger lower bound on each of its four rim sides. Each original assignment belongs to one child. Prices from a parent can initialize both child solves. This is a way to continue the search on a family without materializing its individual contact graphs.

## Checked output and entry points

On [the recorded input](../finish/remaining.g6), [the first pass](weak.log) proved 77,743 out of 98,282 cases. [A second pass](retry.log) allowed more iterations for the numerical proposal and used exactly the same rigorous comparison. It proved another 4,479, leaving [16,060 open families](weak-open.g6). Run `bash replay.sh` followed by `bash retry.sh` from this directory. The digest checks in [the top-level script](../check.sh) compare the actual streams with the archived files.

The [final profile](../finish/final-profile.log) gives two direct test cases, using zero-based row indices. Row 10157 is the reference triangulation with at least one inserted edge, and row 11323 has the other numerical structure's triangulation, also with at least one insertion. Neither is excluded by an all-contact certificate. The displayed permutations take mesh labels to reference or trial labels. For the reference, [four.py](four.py) checks the finite group calculation and generates the [four starting cells](four.json) of the cover in the [research plan](../History/ROUTE.md).
