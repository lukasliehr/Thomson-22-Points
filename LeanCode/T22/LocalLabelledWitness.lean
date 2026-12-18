import Mathlib.Tactic.FinCases
import T22.LocalLabelledPolynomials
import T22.LocalLabelledBox

/-! Weighted squares and pair losses on the certificate domain.
The checks are independent of the configuration. All side conditions
apart from polynomial equality are finite inequalities on the data. -/
noncomputable section
namespace T22.Labelled
open MvPolynomial Finset CAP.ThreePoint CAP.Wsos
open scoped RealInnerProductSpace

def determinant (u v w : Poly) := 1 + 2*u*v*w - u^2 - v^2 - w^2

theorem determinant_nonneg {Y : Config} (hy : admissible Y) (x : Vector3)
    (i j k : Label) {u v w : Poly} (hu : eval x u = ⟪Y i,Y j⟫)
    (hv : eval x v = ⟪Y i,Y k⟫) (hw : eval x w = ⟪Y j,Y k⟫) :
    0 ≤ eval x (determinant u v w) := by
  simpa only [determinant,map_pow,map_sub,map_add,map_mul,map_one,map_ofNat,hu,hv,hw]
    using gram_nonneg (hy.2 i) (hy.2 j) (hy.2 k)

structure Sheet where
  data : Data
  I : Label → Label → Span
  chord : ∀ i j, Chord (I i j)
  pair : Label → Label → Witness
  triple : Label → Label → Label → Witness

namespace Sheet

def c (S : Sheet) (i j k : Label) := (S.triple i j k).tail.floor
def ε (S : Sheet) (i j : Label) := loss (S.pair i j).tail.floor (S.chord i j).lo

def bound (S : Sheet) : ℝ :=
  dsum3 S.c / 6 - (∑ i, S.data.rootCost i) - (∑ i, S.data.labelCost i) - off S.ε / 2

def PairCheck (S : Sheet) (e : Label → Label → Uni) (i j : Label) : Prop :=
  let r := (S.chord i j).toSpan.affine 0
  1 - r * S.data.pairPoly e i j (1 - C (1/2 : ℝ) * r^2) = (S.pair i j).expand 0

def TripleCheck (S : Sheet) (i j k : Label) : Prop :=
  let u := (S.I i j).affine 0
  let v := (S.I i k).affine 1
  let w := (S.I j k).affine 2
  S.data.triplePoly i j k u v w = (S.triple i j k).expand (determinant u v w)

structure Checks (S : Sheet) (e : Label → Label → Uni) (b : ℝ) : Prop where
  pair : ∀ i j, i ≠ j → S.PairCheck e i j
  triple : ∀ i j k, Distinct3 i j k → S.TripleCheck i j k
  total : b ≤ S.bound

theorem pair_sound (S : Sheet) (e : Label → Label → Uni) {Y : Config}
    (hy : admissible Y) (hY : InBox S.I Y) {i j : Label} (h : i ≠ j) (ok : S.PairCheck e i j) :
    K (S.data.roots Y) (S.data.shares Y) (S.data.zonal Y) (extras e Y) i j ≤
      ‖Y i - Y j‖⁻¹ + S.ε i j :=
  let s := S.chord i j
  let r := s.toSpan.affine 0
  let d := ‖Y i - Y j‖
  let x : Vector3 := fun _ => s.toSpan.coord d
  have hm := s.mem hy (hY i j h)
  have hX : Cube x := fun _ => s.toSpan.cube hm
  have hr : eval x r = d := s.toSpan.eval_affine rfl
  have ht : eval x (1 - C (1/2 : ℝ) * r^2) = ⟪Y i,Y j⟫ :=
    have hd : d^2 = 2 - 2*⟪Y i,Y j⟫ := chord_sq hy i j
    by rw [map_sub,map_one,map_mul,eval_C,map_pow,hr,hd]; ring
  have he := (S.pair i j).bound hX (d := 0) (by simp) (p :=
    1 - r * S.data.pairPoly e i j (1 - C (1/2 : ℝ) * r^2)) ok
  of_minorant s.positive hm.1 (by
    simpa only [map_sub,map_one,map_mul,hr,S.data.eval_pairPoly e hy x i j ht] using he)

theorem triple_sound (S : Sheet) {Y : Config} (hy : admissible Y)
    (hY : InBox S.I Y) {i j k : Label} (h : Distinct3 i j k) (ok : S.TripleCheck i j k) :
    S.c i j k ≤ tri (S.data.roots Y) (S.data.shares Y) i j k :=
  let x : Vector3 := ![(S.I i j).coord ⟪Y i,Y j⟫, (S.I i k).coord ⟪Y i,Y k⟫, (S.I j k).coord ⟪Y j,Y k⟫]
  have hX : Cube x := fun a => by
    fin_cases a
    · exact (S.I i j).cube (hY i j h.1)
    · exact (S.I i k).cube (hY i k h.2.1)
    · exact (S.I j k).cube (hY j k h.2.2)
  have hu : eval x ((S.I i j).affine 0) = ⟪Y i,Y j⟫ := (S.I i j).eval_affine rfl
  have hv : eval x ((S.I i k).affine 1) = ⟪Y i,Y k⟫ := (S.I i k).eval_affine rfl
  have hw : eval x ((S.I j k).affine 2) = ⟪Y j,Y k⟫ := (S.I j k).eval_affine rfl
  ((S.triple i j k).bound hX (determinant_nonneg hy x i j k hu hv hw)
    (p := S.data.triplePoly i j k ((S.I i j).affine 0) ((S.I i k).affine 1)
      ((S.I j k).affine 2)) ok).trans_eq (S.data.eval_triplePoly Y x i j k hu hv hw)

theorem bound_sound {S : Sheet} {e : Label → Label → Uni} {b : ℝ}
    (h : S.Checks e b) {Y : Config} (hy : admissible Y) (hY : InBox S.I Y) :
    b ≤ energy Y + off (extras e Y) / 2 :=
  have he : S.bound = lower (S.data.roots Y) S.c (S.data.zonal Y) S.ε := by
    simp only [bound,lower,trace,S.data.eval_rootCost hy,S.data.eval_labelCost hy]
  h.total.trans (he.trans_le
    (compare (Y := Y) (share := S.data.shares Y) (extra := extras e Y)
      (S.data.roots_nonneg hy) (S.data.zonal_nonneg hy)
      (fun i j k hd => S.triple_sound hy hY hd (h.triple i j k hd))
      (fun i j hd => S.pair_sound e hy hY hd (h.pair i j hd))))

end Sheet
end T22.Labelled
