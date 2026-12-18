import T22.TwoBand
import T22.ForcePlainProgram

/-! An enclosure of either orientation of the determinant radical by
two rational functions. The error numerator is a product of squares.
We can reuse the same two polynomials on an entire band. -/
noncomputable section
namespace T22.Two
open ForceBern

def A (d : ℝ) := 2*(16/100)*(d+(49/100)^2) + 2*(49/100)*(d+(16/100)^2)
def B (d : ℝ) := (d+(16/100)^2)*(d+(49/100)^2) + 4*(16/100)*(49/100)*d

theorem posA {d : ℝ} (hd : 0 ≤ d) : 0 < A d := by unfold A; positivity
theorem posB {d : ℝ} (hd : 0 ≤ d) : 0 < B d := by unfold B; positivity

theorem tangent (v : ℝ) : v * A (v^2) ≤ B (v^2) :=
  sub_nonneg.mp (by
    rw [show B (v^2) - v * A (v^2) = ((v-16/100)*(v-49/100))^2 by unfold A B;ring]
    exact sq_nonneg _)

def tests (shared : Bool) (p q d : ℝ) :=
  0 ≤ p * A d + q * B d ∧
    if shared then 0 ≤ p*B d + q*(d*A d) else 0 ≤ p*A d - q*B d

theorem tests_ok {v d p q : ℝ} {c : Bool} (hd : v^2 = d) (hv : c = true → 0 ≤ v)
    (h : tests c p q d) : 0 ≤ p + v*q := by
  subst d
  have ha := posA (sq_nonneg v)
  have hb := posB (sq_nonneg v)
  rcases le_total q 0 with hq|hq
  · exact nonneg_of_mul_nonneg_left (by
      linarith only [h.1,mul_le_mul_of_nonpos_left (tangent v) hq] :
        0 ≤ (p + v*q)*A (v^2)) ha
  have e := h.2
  cases c
  · have lo := tangent (-v)
    rw [neg_sq] at lo
    simp only [Bool.false_eq_true,if_false] at e
    exact nonneg_of_mul_nonneg_left (by
      linarith only [e,mul_le_mul_of_nonneg_left lo hq] : 0 ≤ (p + v*q)*A (v^2)) ha
  · rw [if_pos rfl] at e
    exact nonneg_of_mul_nonneg_left (by
      linarith only [e,mul_le_mul_of_nonneg_left (tangent v) (mul_nonneg hq (hv rfl))] :
        0 ≤ (p + v*q)*B (v^2)) hb

open ForcePlain (w435 w475 w515 Index inv err poly coord Allowed Rates)
def slope (i : Index) (x : ℝ) := poly (inv i) (coord i x)
def small (w : Witness) :=
  |(w.opening:ℝ)/2^52| ≤ 1/100 ∧ |(w.normal:ℝ)/2^52*base w| ≤ 1/100

def coeffOK (w : Witness) : Prop :=
  100*w.opening.natAbs ≤ 2^52 ∧
  100*w.normal.natAbs*Nat.sqrt (10^36 / (10^6-w.endpoint.natAbs^2)) ≤ 2^52*10^15
instance (w : Witness) : Decidable (coeffOK w) := by unfold coeffOK; infer_instance

theorem small_coeff (w : Witness) (hw : w ∈ witnesses) : small w := by
  have h : coeffOK w := ForcePlain.cases_w (P := coeffOK) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) w hw
  have ident (a : ℤ) : |(a:ℝ)| = (a.natAbs:ℝ) := by rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  have h₁ : 100*|(w.opening:ℝ)| ≤ 2^52 := by rw [ident]; exact_mod_cast h.1
  have h₂ : 100*|(w.normal:ℝ)| * (Nat.sqrt (10^36 / (10^6-w.endpoint.natAbs^2)):ℝ) ≤ 2^52*10^15 :=
    by rw [ident]; exact_mod_cast h.2
  unfold small base
  rw [abs_mul,abs_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^52),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (Nat.sqrt (10^36 / (10^6-w.endpoint.natAbs^2)):ℝ)/10^15)]
  constructor
  · linarith only [h₁]
  · linarith only [h₂]

theorem accuracy {w : Witness} (h : Rates w) {i : Index} {x : ℝ} (hx : Allowed i x) :
    |slope i x - f x ^ 3| ≤ 1/25000000 :=
  have e : err i ≤ 2161727822 := by fin_cases i <;> decide
  have d : (err i:ℝ) ≤ 2161727822 := by exact_mod_cast e
  (h i x hx).2.trans (by linarith only [d])

end T22.Two
