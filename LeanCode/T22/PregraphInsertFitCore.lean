import T22.PregraphInsertFitBase

/-! The residuals are Chebyshev series on [-1,1]. For the fee, the
constant coefficient covers the whole tail. The inverse uses the
sum of absolute values including the constant. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open Finset CAP.Wsos
open T22.ForceCross (R cheb cheb_val)
open T22.Pregraph.Data.Code (Pt price)

def signal (d : Difference) (x : ℝ) :=
  ∑ i ∈ range d.tail.length, ((d.tail.getD i 0:ℤ):ℝ) * tV x (i+1)

theorem wave (d : Difference) {x : ℝ} (hx : |x| ≤ 1) :
    |signal d x| ≤ d.mass := by
  rw [Difference.mass,Nat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left (abs_tV_le hx (i+1))
    (abs_nonneg ((d.tail.getD i 0:ℤ):ℝ))

theorem repr_code {d : Difference} (hd : 0 < d.den) (x : ℝ) :
    (d.code (R.onevar 0)).val x 0 0 = ((d.c:ℝ)+signal d x)/d.den := by
  have e : (R.onevar 0).val x 0 0 = x := by simp
  simp only [Difference.code,R.val_div _ _ hd,R.val_add,R.val_int,R.val_sum,
    R.val_mul,cheb_val,e,signal]

theorem fee_bounds {d : Difference} {M : ℕ} (h : d.ValidFee M) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ (d.code (R.onevar 0)).val x 0 0 ∧
    (d.code (R.onevar 0)).val x 0 0 ≤ M/10^12 := by
  have hp : (0:ℝ) < d.den := by exact_mod_cast h.1
  have hl : (d.mass:ℝ) ≤ d.c := by exact_mod_cast h.2.1
  have hu : ((d.c:ℝ)+d.mass)*10^12 ≤ (M:ℝ)*d.den := by exact_mod_cast h.2.2
  have ht := abs_le.mp (wave d hx)
  rw [repr_code h.1]
  exact ⟨div_nonneg (by linarith only [hl,ht.1]) hp.le,
    (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith only [hu,ht.2])⟩

theorem inv_bounds {d : Difference} {ε N : ℕ} (h : d.ValidInv ε N) {x : ℝ} (hx : |x| ≤ 1) :
    |(d.code (R.onevar 0)).val x 0 0| ≤ (ε:ℝ)/2^56 := by
  have hp : (0:ℝ) < d.den := by exact_mod_cast h.1
  have hu : ((d.c.natAbs:ℝ)+d.mass)*2^56 ≤ (ε:ℝ)*d.den := by exact_mod_cast h.2.1
  have h₀ : |(d.c:ℝ)| = (d.c.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [repr_code h.1,abs_div,abs_of_pos hp,div_le_div_iff₀ hp (by norm_num)]
  have he := abs_add_le (d.c:ℝ) (signal d x)
  rw [h₀] at he
  linarith only [hu,he,wave d hx]

set_option maxHeartbeats 1500000 in
theorem within (i : Fin 9) (t : ℝ) (h : (span i).contains t) :
    |coord i t| ≤ 1 := by
  fin_cases i <;>
    norm_num [span,coord,ForceBern.Span.coord,ForceBern.Span.contains,ForceBern.width] at h ⊢
  all_goals exact abs_le.mpr ⟨by linarith only [h.1,h.2],by linarith only [h.1,h.2]⟩

set_option maxHeartbeats 2500000 in
theorem adjusted (i : Fin 9) (t : ℝ) :
    (valR i (R.onevar 0)).val (coord i t) 0 0 = t ∧
    (atR i (R.onevar 0)).val (coord i t) 0 0 = (⟨key i,t⟩ : Side).normArg := by
  fin_cases i <;>
    norm_num [valR,atR,show (1475:ℤ).toNat = 1475 from rfl, show (461:ℤ).toNat = 461 from rfl,coord,span,Side.normArg,box,key,ForceBern.Span.coord,ForceBern.width,
      R.val_div _ _ (show 0 < 2000 by decide),R.val_div _ _ (show 0 < 461 by decide),
      R.val_div _ _ (show 0 < 1475 by decide)]
  all_goals constructor <;> ring

end T22.Pregraph.Insert.Fit
