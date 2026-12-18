import T22.TwoBlend
import T22.TwoFeeData
import T22.ForcePlainShift

/-! Split the blended lower bound into its universal angular part
and the radial correction that varies by interval. -/
noncomputable section
namespace T22.Two
open ForceBern ForcePlain Finset

def inphase (w : Witness) (m : Mode) (t a b : ℝ) : ℝ :=
  let block' := block w m
  (wave (b-t*a) (det t a b) m.val).1 * J block' (basis block' m a) (marker w block' m 0)

def outphase (w : Witness) (m : Mode) (t a b : ℝ) : ℝ :=
  let block' := block w m
  (wave (b-t*a) (det t a b) m.val).2 * J block' (basis block' m a) (marker w block' m 1)

def cosine (w : Witness) (t a b : ℝ) :=
  Move.kernel w t a b - (∑ m, inphase w m t a b) - (∑ m, inphase w m t b a)
def sine (w : Witness) (t a b : ℝ) :=
  -((∑ m, outphase w m t a b) + (∑ m, outphase w m t b a))

def variableP (w : Witness) (i j : Index) (t a b χ : ℝ) :=
  plain w 2 i j t a b + Move.kernel w t a b + 77*τ w +
    poly (feePoly w) ((1000*t-475)/40) + adjustP w i j t a b χ

def P (i j : Index) (t a b χ : ℝ) :=
  blend t (fun w => variableP w i j t a b χ) - blend t (fun w => cosine w t a b)
def Q (i j : Index) (t a b : ℝ) :=
  blend t (fun w => adjustQ w i j a b) - blend t (fun w => sine w t a b)

def Fees := ∀ w ∈ witnesses, ∀ t ∈ full,
   poly (feePoly w) ((1000*t-475)/40) ≤ (∑ m, fee w m t)/10
def ErrorBounds := ∀ w ∈ witnesses, Rates w

variable {w : Witness} {t a b v : ℝ} {i j : Index}

theorem full_top (ht : t ∈ full) : Allowed 2 t := by
  norm_num [Allowed,show span 2 = ⟨435,795⟩ by rfl,Span.contains]
  constructor <;> linarith only [ht.1,ht.2]

theorem endpoint_le (er : ErrorBounds) (ff : Fees) (hw : w ∈ witnesses)
    (ht : t ∈ full) (ha : Allowed i a) (hb : Allowed j b) (hv : v^2 = det t a b) (χ : ℝ) :
    variableP w i j t a b χ - cosine w t a b + v * (adjustQ w i j a b - sine w t a b)
      ≤ marked w t a b v χ := by
  have e := plain_le hw (er w hw) (full_top ht) ha hb ((sq_nonneg v).trans_eq hv)
  have d := adjust_le hw (er w hw) (full_top ht) ha hb hv χ
  have h (r s : ℝ) : bonus w t r s v =
      (∑ m, inphase w m t r s) + v * (∑ m, outphase w m t r s) + (∑ m, fee w m t)/20 := by
    simp only [bonus,gain,inphase,outphase,sum_add_distrib,mul_sum]
  rw [marked, h, h, variableP,cosine,sine]
  linarith only [e,d,ff w hw t ht]

theorem target_le (er : ErrorBounds) (ff : Fees)
    (ht : t ∈ full) (ha : Allowed i a) (hb : Allowed j b) (hv : v^2 = det t a b) (χ : ℝ) :
    P i j t a b χ + v * Q i j t a b ≤ target t a b v χ := by
  refine le_trans ?_ (blend_mono ht (g := fun w => variableP w i j t a b χ - cosine w t a b +
    v * (adjustQ w i j a b - sine w t a b)) (h := fun w => marked w t a b v χ)
      (fun w hw => endpoint_le er ff hw ht ha hb hv χ))
  unfold P Q blend
  exact le_of_eq (by ring)

inductive Kind where | upper | minus | plus

def combine (k : Kind) (p q d : ℝ) :=
  match k with
  | .upper => p*A d + q*B d
  | .minus => p*A d - q*B d
  | .plus => p*B d + q*(d*A d)

def shared (k : Kind) (t a b : ℝ) :=
  combine k (blend t (fun w => cosine w t a b)) (blend t (fun w => sine w t a b)) (det t a b)

def extra (k : Kind) (i j : Index) (t a b χ : ℝ) :=
  combine k (blend t (fun w => variableP w i j t a b χ)) (blend t (fun w => adjustQ w i j a b))
    (det t a b)

theorem subtract (k : Kind) (i j : Index) (t a b χ : ℝ) :
    extra k i j t a b χ - shared k t a b =
    combine k (P i j t a b χ) (Q i j t a b) (det t a b) := by
  cases k <;> simp only [extra,shared,combine,P,Q] <;> ring

end T22.Two
