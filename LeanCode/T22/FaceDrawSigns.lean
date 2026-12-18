import T22.FaceDrawDet
import Mathlib.Tactic.Linarith

/-! Boolean consequences of the alternating determinant identities. The
orientation of an edge is recorded from its first endpoint to its second. -/
noncomputable section
namespace T22.FaceDraw

def pos (x : ℝ) : Bool := decide (0 < x)
theorem pos_yes {x : ℝ} : pos x = true ↔ 0 < x := decide_eq_true_iff
theorem pos_no {x : ℝ} : pos x = false ↔ x ≤ 0 := by simp [pos]
theorem pos_neg {x : ℝ} (hx : x ≠ 0) : pos (-x) = !(pos x) := by
  rcases lt_or_gt_of_ne hx with h|h
  · simp [pos,h.not_gt, neg_pos.mpr h]
  · simp [pos,h,not_lt.mpr (neg_nonpos.mpr h.le)]

theorem pos_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    pos (x*y) = (pos x == pos y) := by
  rcases lt_or_gt_of_ne hx with h|h <;> rcases lt_or_gt_of_ne hy with k|k
  · simp [pos,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [pos,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [pos,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  · simp [pos,h,k,mul_pos h k]

def mixed (a b c : Bool) := !((a==b) && (b==c))
theorem balance {x y z : ℝ} (hx : x ≠ 0) (_hy : y ≠ 0) (_hz : z ≠ 0)
    (he : x+y+z = 0) : mixed (pos x) (pos y) (pos z) := by
  simp only [mixed,pos,Bool.not_eq_true',Bool.and_eq_false_iff]
  grind

def before (a b c : Bool) := if a=b then c else !a
def sign (a : Bool) : ℤ := if a then 1 else -1
def tick (a : Bool) : ℤ := if a then 1 else 0
def corner (v d s : Bool) : ℤ := tick d - tick (before v d s)
def cone (d a b r : Bool) : ℤ := if (a=d ∧ b=d ∧ r=d) then sign d else 0
def spoke (v a c y : Bool) : ℤ := if (a=v ∧ c≠v ∧ y≠v) then -(sign v) else 0

theorem turntable : ∀ a b c d e f : Bool,
    mixed (a==e) (!(b==f)) (c==d) →
    ((before a b d → before b c e → before a c f) ∧
      (f → ((before a b d ∧ before b c e) ∨ (before b c e ∧ before c a (!f)) ∨
        (before c a (!f) ∧ before a b d)) → d ∧ e)) := by decide +kernel

theorem reverse_table : ∀ a b c : Bool, before a b c = !(before b a (!c)) := by
  decide +kernel
theorem cone_reverse : ∀ d a b r : Bool, cone (!d) (!b) (!a) (!r) = -cone d a b r := by
  decide +kernel
theorem spoke_reverse : ∀ v a c y : Bool, spoke (!v) c a (!y) = -spoke v a c y := by
  decide +kernel
theorem incident : ∀ v d c s : Bool,
    corner v d s - cone d c v (!s) = 0 - spoke v d c s := by decide +kernel

/- For four distinct endpoints, the fan count changes by the difference of
the two spoke counts, unless the two original arcs have a positive intersection. -/
set_option maxHeartbeats 3000000 in
theorem winding_table : ∀ d v a b c f r s x y : Bool,
    mixed (a==f) (!(b==c)) (!(d==v)) →
    mixed (b==s) (!(f==r)) (!(x==d)) →
    mixed (c==r) (!(a==s)) (!(y==d)) →
    mixed (a==x) (b==y) (v==r) →
    mixed (c==x) (f==y) (v==s) →
    ¬(r ≠ s ∧ r = y ∧ s = x) →
    cone d a b r - cone d c f s = spoke v (!b) (!f) x - spoke v a c y := by
  decide +kernel
end T22.FaceDraw
