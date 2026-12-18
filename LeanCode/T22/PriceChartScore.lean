import T22.PriceChartRamp

/-! Shift the tensor corrections into three independent six-point
minima. The affine remainder is rounded in the direction of each
coefficient before the twelve signed entries are summed. -/
noncomputable section
namespace T22.Price.Chart.Batch
open Finset
open Tri (Weight Index Vec Input)
open T22.Price.Chart.Affine (addr count)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def constant (g : Weight) := g.fixed - Tri.errorCost g
def score (w : Bool) (g : Weight) (n : ℕ) :=
  constant g + anchor w g.d n + smallest w 0 g.a g.d n +
    smallest w 1 g.b g.d n + smallest w 2 g.c g.d n

variable {w : Bool} {i j k : ℕ}

theorem raw (d : Vec) (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (a b c : Input) (r : Index) :
    let n := addr w i j k
    d r * Affine.val w r (start d r) n +
      a.val * (d r * Affine.val w r (axis 0) n) +
      b.val * (d r * Affine.val w r (axis 1) n) +
      c.val * (d r * Affine.val w r (axis 2) n) ≤
    d r * Fit.tensor w i j k a b c r :=
  have h := Affine.bounds w i j k hi hj hk a b c r
  have e₀ : axis 0 = 2 := rfl
  have e₁ : axis 1 = 3 := rfl
  have e₂ : axis 2 = 4 := rfl
  by
    simp only [e₀,e₁,e₂,start]
    split
    next hs => linarith only [mul_le_mul_of_nonpos_left h.2 hs.le]
    next hs => linarith only [mul_le_mul_of_nonneg_left h.1 (le_of_not_gt hs)]

theorem tilted (d : Vec) (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (a b c : Input) :
    let n := addr w i j k
    anchor w d n + a.val*slope w 0 d n + b.val*slope w 1 d n + c.val*slope w 2 d n ≤
      Tri.terms d (Fit.tensor w i j k) a b c :=
  by
    simpa only [anchor,slope,dot_eq,Tri.terms,sum_add_distrib,← mul_sum] using
      sum_le_sum (s := univ) (fun r _ => raw d hi hj hk a b c r)

theorem score_bound (g : Weight) (hi : i < Fit.count w false) (hj : j < Fit.count false w)
    (hk : k < Fit.count false w) (a b c : Input) :
    score w g (addr w i j k) ≤ Tri.panel g w i j k a b c :=
  let n := addr w i j k
  let ⟨_,x,y,z⟩ := bounds hi hj hk
  have h₀ : smallest w 0 g.a g.d n ≤ Tri.terms g.a (Tri.first w i) a b c +
      a.val * slope w 0 g.d n :=
    (least_le _ a).trans_eq (by
      change candidate w 0 g.a g.d a n = _
      rw [candidate,show pos w 0 n = i from x,scalar,dot_eq]
      cases w <;> rfl)
  have h₁ : smallest w 1 g.b g.d n ≤ Tri.terms g.b (Tri.second w j) a b c +
      b.val * slope w 1 g.d n :=
    (least_le _ b).trans_eq (by
      change candidate w 1 g.b g.d b n = _
      rw [candidate,show pos w 1 n = j from y,scalar,dot_eq]
      cases w <;> rfl)
  have h₂ : smallest w 2 g.c g.d n ≤ Tri.terms g.c (Tri.third w k) a b c +
      c.val * slope w 2 g.d n :=
    (least_le _ c).trans_eq (by
      change candidate w 2 g.c g.d c n = _
      rw [candidate,show pos w 2 n = k from z,scalar,dot_eq]
      cases w <;> rfl)
  by
    unfold score Tri.panel constant
    linarith only [h₀,h₁,h₂,tilted g.d hi hj hk a b c]

end T22.Price.Chart.Batch
