# Two triangulations suffice as templates

Use the [final case list](meshes.txt), including the other possibility of the tetrahedral solution when stating a theorem about all global minimizers. Let $A$ and $B$ be the triangulations with original weak row numbers **1964** and **12280**, respectively.

**Proposition.** Each global minimizer admits a numbering for which at least 58 of the 60 edges and at least 36 of the 40 triangular faces of one of $A,B$ are shared by its completed mesh. In fact at most two diagonal replacements with disjoint face interiors suffice. Both templates have twelve vertices of degree five and ten of degree six. They are themselves related by one diagonal replacement.

The [relabellings](two.tsv) contain one certificate per graph, including the candidate. At a listed edge $uv$ in the indicated template take its two incident triangular faces with opposite labels $w,z$. Remove $uv$ and add $wz$. The [checker](two.py) verifies the four labels, absence of the new diagonal and disjointness of all the pairs of removed faces. It compares all 231 adjacencies to the stated graph using the explicit permutation. The graph numbered 12280 changes to 1964 by replacing its edge $(4,11)$ with $(3,12)$ and relabelling. The [counts](two.log) include the candidate. Every change removes at most two template triangles, proving the face bound. The assertion concerns labelled graph incidence only. A changed diagonal need not be Delaunay in any actual realization.

## Metric consequence

Among the 60 positions of one of the two templates, at least 58 products exceed $l=.334978$ and at least 52 are genuine contacts, with product at least $a=.475$. There are at most two genuine contacts outside these 60 positions. These conclusions use the six-insertion bound in the [completion lemma](../../maps/GEOMETRY.md). Among the 40 template triangles at least 36 carry the face Gram bound
$$
 G_F-(.817)^2\mathbf1\mathbf1^T\succeq 0,
$$
and at least 24 of those are true three-contact faces, since each insertion affects at most two faces.

The result suggests two comparisons, one on each template. For an unconditional test on a template, use a variable indicating that a listed replacement is active at a given edge. The possible joint values of the variables are given by the rows of the table for that template. The indicators of unchanged faces are affine in these variables, because the two modified pairs of faces never overlap. At each unchanged face one can impose the [conditional moment forms](../../third/CONDITIONAL.md). On a changed pair of faces the opposite diagonal and its two new faces are known explicitly, so the same forms can be used there with the replacement indicator. This would preserve a fixed incidence system while sharing numerical coefficients across meshes. The two-template proposition is proved here. The proposed joint energy certificate is still to be found.
