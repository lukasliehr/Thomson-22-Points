# A Delaunay cut for the weak families

Consider a weak edge $AB$ inserted by the [completion rule](../../maps/GEOMETRY.md).
Put $t=A\cdot B$, and, for the third vertex of either incident face,
$u=A\cdot C$, $v=B\cdot C$. The letter $C$ ranges over the two faces.
The [structural estimates](../../structure/README.md) imply

$$ .334978\le t\le .475,\qquad .515\le u,v\le .795. $$

Each face has circumheight greater than $.817$. Define

$$
 q=\sqrt{(1+t)/2},\quad g_0=\sqrt{(1-t)/2},\quad
 s=\frac{u+v}{2q},\quad z=\frac{u-v}{\sqrt{2(1-t)}},\quad
 g=\sqrt{1-s^2-z^2},\quad D=1+t-u-v.
$$

The slope of this face in the completion lemma is $w=(q-s)/g$, with
$g>0$ and $D=2qgw$. The Delaunay choice gives $\sum_C w\ge0$, and the
height bound gives $|w|\le\sqrt{q^2/.817^2-1}<.325$.
For $d=(1+s/q)/2$, algebra gives the identity

$$ D-2qg_0 w
 =\frac{D(g^2-g_0^2)}{g(g+g_0)}
 =\frac{dD^2-D z^2}{g(g+g_0)}. $$

The script `python3 -B next/candidate/cut.py` checks the scalar endpoints
using rationals. We have $d>.849$, $q<.859$, $.512<g_0<.577$, $g<.801$.
If $D>0$, then $s<q$ and
$g^2\ge (1-.475)/2-.28^2/(2(1-.475))>.433^2$.
Hence $d/(g(g+g_0))>.75$, and when $D>0$,

$$ \frac{D z^2}{g(g+g_0)}
 \le \frac{2(.859)(.325)}{2(1-.475)(.945)}(u-v)^2
 < .60(u-v)^2 $$

whenever $u\ne v$, with equality of the zero terms for $u=v$.
This gives a degree-two face cut
$$ \sum_C\left[D-.75D^2+.60(u-v)^2\right]\ge0. $$

A different form has a much smaller loss when the two rim products are
similar. For $D\le0$ the displayed identity has a nonnegative right side.
For $D>0$, complete the square $dD^2-Dz^2\ge-z^4/(4d)$. The right side
of the identity is thus at least $-.66(u-v)^4$. This proves

$$ \sum_C\left[D+.66(u-v)^4\right]\ge0. $$

For **any** real $m$, the fourth power is at most
$2(.28)^2((u-m)^2+(v-m)^2)$, by the rim interval and Cauchy–Schwarz.
Write $p_m(x)=x-.104(x-m)^2$. We obtain one separable inequality on each
weak edge and its four rim products $r$,

$$ \sum_{\rm rim} p_m(r) \le 2(1+t). $$

In particular, let $h_e$ count the lost common neighbors of a strong
edge $e$. Since each triangle is facial and contains at most one weak edge,
$h_e$ is the number of weak-edge rims containing $e$. Summation gives

$$ \sum_{e\text{ strong}} h_e p_m(t_e) \le 2\sum_{e\text{ weak}}(1+t_e). $$

The [family test](../../families/README.md) may add
$+\lambda h_e p_m(t_e)$ on a strong pair and $-2\lambda(1+t_e)$ on a
weak pair with any common $\lambda\ge0$. The total added quantity is
nonpositive, so the resulting lower bound remains valid for $E$.
One can also choose a different nonnegative multiplier per weak-edge
candidate and charge the corresponding rim terms locally at their
vertices. The summed formula with one multiplier needs only the original
pair states.
