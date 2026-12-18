import T22.TightFitCode

/-! The residuals are Chebyshev series on [-1,1]. For the fee, the
constant coefficient covers the whole tail. The inverse uses the
sum of absolute values including the constant. -/
noncomputable section
namespace T22.TightCnt.Fit
open Finset CAP.Wsos
open T22.ForceCross (R cheb cheb_val)
open T22.TightCnt.Data.Code (Pt price)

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

theorem fee_bounds {d : Difference} (h : d.ValidFee) {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ (d.code (R.onevar 0)).val x 0 0 ∧
    (d.code (R.onevar 0)).val x 0 0 ≤ 12/10^8 := by
  have hp : (0:ℝ) < d.den := by exact_mod_cast h.1
  have hl : (d.mass:ℝ) ≤ d.c := by exact_mod_cast h.2.1
  have hu : ((d.c:ℝ)+d.mass)*10^8 ≤ 12*d.den := by exact_mod_cast h.2.2
  have ht := abs_le.mp (wave d hx)
  rw [repr_code h.1]
  exact ⟨div_nonneg (by linarith only [hl,ht.1]) hp.le,
    (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith only [hu,ht.2])⟩

theorem inv_bounds {d : Difference} {ε : ℕ} (h : d.ValidInv ε) {x : ℝ} (hx : |x| ≤ 1) :
    |(d.code (R.onevar 0)).val x 0 0| ≤ (ε:ℝ)/2^56 := by
  have hp : (0:ℝ) < d.den := by exact_mod_cast h.1
  have hu : ((d.c.natAbs:ℝ)+d.mass)*2^56 ≤ (ε:ℝ)*d.den := by exact_mod_cast h.2.1
  have h₀ : |(d.c:ℝ)| = (d.c.natAbs:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [repr_code h.1,abs_div,abs_of_pos hp,div_le_div_iff₀ hp (by norm_num)]
  have he := abs_add_le (d.c:ℝ) (signal d x)
  rw [h₀] at he
  linarith only [hu,he,wave d hx]

theorem within (i : Fin 5) (t : ℝ) (h : (span i).contains t) :
    |coord i t| ≤ 1 := by
  fin_cases i <;>
    norm_num [span,coord,ForceBern.Span.coord,ForceBern.Span.contains,ForceBern.width] at h ⊢
  all_goals exact abs_le.mpr ⟨by linarith only [h.1,h.2],by linarith only [h.1,h.2]⟩

theorem adjusted (i : Fin 5) (t : ℝ) :
    (valR i (R.onevar 0)).val (coord i t) 0 0 = t ∧
    (atR i (R.onevar 0)).val (coord i t) 0 0 = (⟨key i,t⟩ : Side).normArg := by
  fin_cases i <;>
    norm_num [valR,atR,show (1475:ℤ).toNat = 1475 from rfl, show (320:ℤ).toNat = 320 from rfl,coord,span,Side.normArg,box,key,ForceBern.Span.coord,ForceBern.width,
      R.val_div _ _ (show 0 < 2000 by decide),R.val_div _ _ (show 0 < 320 by decide),
      R.val_div _ _ (show 0 < 1475 by decide)]
  all_goals first | constructor <;> ring | ring

theorem evaluate (i : Fin 5) (t : ℝ) (h : (span i).contains t)
    (hf : exactFee i = true) (hv : exactInv i = true)
    (hl : (feeRest i).ValidFee) (he : (invRest i).ValidInv (err i)) :
    let x := coord i t
    0 ≤ rowTight.pair ⟨key i,t⟩ - poly (lower i) x ∧
    rowTight.pair ⟨key i,t⟩ - poly (lower i) x ≤ 12/10^8 ∧
    |poly (inv i) x - (rowTight.inv (key i)).approx ⟨key i,t⟩| ≤ (err i:ℝ)/2^56 := by
  let x := coord i t
  let u := R.onevar 0
  have hx : |x| ≤ 1 := within i t h
  have hu : u.val x 0 0 = x := by simp [u]
  have hpt : Data.Code.coord (point i u) x 0 0 = ⟨key i,t⟩ := by
    change (⟨key i,(valR i u).val x 0 0⟩ : Side) = _
    rw [(adjusted i t).1]
  have hg : Data.Code.good (point i u) x 0 0 := by
    rw [Data.Code.good,hpt]
    exact (adjusted i t).2
  have hf' := ForcePlain.zero_sound (a:=price rowTight (point i u) -
    ForcePlain.polyR (lower i) u - (feeRest i).code u) hf x 0 0
  rw [R.val_sub,R.val_sub,Data.Code.price_val rowTight hg,hpt,
    ForcePlain.poly_val,hu,sub_eq_zero] at hf'
  have hv' := ForcePlain.zero_sound (a:=TightCnt.poly (rowTight.inv (key i)).num (atR i u) -
    ForcePlain.polyR (inv i) u - (invRest i).code u) hv x 0 0
  rw [R.val_sub,R.val_sub,TightCnt.poly_val,(adjusted i t).2,
    ForcePlain.poly_val,hu,sub_eq_zero] at hv'
  have hf₀ := fee_bounds hl hx
  have hv₀ := inv_bounds he hx
  change 0 ≤ rowTight.pair ⟨key i,t⟩ - ForcePlain.poly (lower i) x ∧
    rowTight.pair ⟨key i,t⟩ - ForcePlain.poly (lower i) x ≤ 12/10^8 ∧
    |ForcePlain.poly (inv i) x - (rowTight.inv (key i)).approx ⟨key i,t⟩| ≤ (err i:ℝ)/2^56
  rw [hf',abs_sub_comm,Curve.approx,hv']
  exact ⟨hf₀.1,hf₀.2,hv₀⟩

end T22.TightCnt.Fit
