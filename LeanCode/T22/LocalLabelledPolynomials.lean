import T22.LocalLabelledForms

/-! Algebraic substitutions into the pair and triple comparisons.
All occurrences of a directed endpoint use the feature table of its root. -/
noncomputable section
namespace T22.Labelled
open MvPolynomial Finset
open scoped RealInnerProductSpace

def extras (e : Label → Label → Uni) (Y : Config) (i j : Label) : ℝ :=
  (e i j).eval ⟪Y i,Y j⟫

namespace Data

def pairPoly (D : Data) (e : Label → Label → Uni) (i j : Label) (u : Poly) : Poly :=
  (∑ k, if i ≠ k ∧ j ≠ k then plug (D.share i j k) u else 0) +
    (D.rootPoly i i j 1 u u + D.rootPoly i j i u 1 u + D.rootPoly i j j u u 1 +
     D.rootPoly j j i 1 u u + D.rootPoly j i j u 1 u + D.rootPoly j i i u u 1) +
      2 * D.zonalPoly i j u - plug (e i j) u

def triplePoly (D : Data) (i j k : Label) (u v w : Poly) : Poly :=
  plug (D.share i j k) u + plug (D.share i k j) v + plug (D.share j k i) w -
    2 * (D.rootPoly i j k u v w + D.rootPoly j i k u w v + D.rootPoly k i j v w u)

theorem eval_one {Y : Config} (hy : admissible Y) (x : Vector3) (i : Label) :
    eval x (1 : Poly) = ⟪Y i,Y i⟫ := by simp [hy.2]

theorem eval_pairPoly (D : Data) (e : Label → Label → Uni) {Y : Config} (hy : admissible Y)
    (x : Vector3) (i j : Label) {u : Poly} (hu : eval x u = ⟪Y i,Y j⟫) :
    eval x (D.pairPoly e i j u) = K (D.roots Y) (D.shares Y) (D.zonal Y) (extras e Y) i j :=
  have hv : eval x u = ⟪Y j,Y i⟫ := hu.trans (real_inner_comm _ _)
  have hi := eval_one hy x i
  have hj := eval_one hy x j
  by simp only [pairPoly,K,allocated,diagonal,shares,extras,map_add,map_sub,map_mul,map_ofNat,
    map_sum,apply_ite (eval x),map_zero,eval_plug,hu, D.eval_zonalPoly Y x i j hu,
    D.eval_rootPoly Y x i i j hi hu hu, D.eval_rootPoly Y x i j i hu hi hv,
    D.eval_rootPoly Y x i j j hu hu hj, D.eval_rootPoly Y x j j i hj hv hv,
    D.eval_rootPoly Y x j i j hv hj hu, D.eval_rootPoly Y x j i i hv hv hi]

theorem eval_triplePoly (D : Data) (Y : Config) (x : Vector3)
    (i j k : Label) {u v w : Poly}
    (hu : eval x u = ⟪Y i,Y j⟫) (hv : eval x v = ⟪Y i,Y k⟫)
    (hw : eval x w = ⟪Y j,Y k⟫) :
    eval x (D.triplePoly i j k u v w) = tri (D.roots Y) (D.shares Y) i j k :=
  have hu' : eval x u = ⟪Y j,Y i⟫ := hu.trans (real_inner_comm _ _)
  have hv' : eval x v = ⟪Y k,Y i⟫ := hv.trans (real_inner_comm _ _)
  have hw' : eval x w = ⟪Y k,Y j⟫ := hw.trans (real_inner_comm _ _)
  by simp only [triplePoly,tri,shares,map_add,map_sub,map_mul,map_ofNat,eval_plug,hu,hv,hw,
    D.eval_rootPoly Y x i j k hu hv hw, D.eval_rootPoly Y x j i k hu' hw hv,
    D.eval_rootPoly Y x k i j hv' hw' hu]

def rootCost (D : Data) (i : Label) :=
  eval (0 : Vector3) (D.rootPoly i i i 1 1 1)

def labelCost (D : Data) (i : Label) := ∑ l, D.Z l i i

theorem eval_rootCost (D : Data) {Y : Config} (hy : admissible Y) (i : Label) :
    D.rootCost i = D.roots Y i i i :=
  let h := eval_one hy (0 : Vector3) i
  D.eval_rootPoly Y 0 i i i h h h

theorem eval_labelCost (D : Data) {Y : Config} (hy : admissible Y) (i : Label) :
    D.labelCost i = D.zonal Y i i := by simp [labelCost,zonal,hy.2,Rank.Zonal.P_one]

end Data
end T22.Labelled
