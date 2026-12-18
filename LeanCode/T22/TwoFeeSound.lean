import T22.TwoFeeCode

/-! The check supplies an exact identity in the normalized variable.
The absolute sum of all nonconstant Chebyshev coefficients bounds
the deviation of the residual from its constant term. -/
noncomputable section
namespace T22.Two.FeeFit
open Finset CAP.Wsos ForcePlain
open T22.ForceCross (R cheb cheb_val)
open T22.ForceCross.Code (sigma_val)

theorem diag_val (w : Witness) (m : Mode) (q : ℕ) (x : ℝ) :
    (diagR w m q).val x 0 0 =
      pairing (block w m) (marker w (block w m) m q) (marker w (block w m) m q) := by
  simp only [diagR,seek_val,R.val_mul,matrix_val,side_val,pairing,dotProduct,Matrix.mulVec]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i.val + m.val = 16 + q
  · rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp only [marker,h,if_true]
    · intro j _ hji
      have e : j.val + m.val ≠ 16 + q := by
        intro hh
        exact hji (Fin.ext (by omega))
      simp [marker,e]
  · simp [marker,h]

theorem part_val (w : Witness) (m : Mode) (t : R) (x : ℝ) :
    (partR w m t).val x 0 0 = fee w m (t.val x 0 0) := by
  simp only [partR,fee,R.val_mul,R.val_pow,R.val_sub,R.val_add,R.val_nat,Nat.cast_one,
    border_val,diag_val]

theorem total_val (w : Witness) (t : R) (x : ℝ) :
    (totalR w t).val x 0 0 = (∑ m, fee w m (t.val x 0 0))/10 := by
  simp only [totalR,R.val_div _ _ (show 0 < 10 by decide),sigma_val,part_val,Nat.cast_ofNat]

theorem rem_bounds {r : Remainder} (h : Valid r) (x : ℝ) (hx : |x| ≤ 1) :
    0 ≤ (remR r (R.onevar 0)).val x 0 0 ∧
    (remR r (R.onevar 0)).val x 0 0 ≤ 1/10^8 := by
  have hp : (0:ℝ) < r.den := by exact_mod_cast h.1
  have hl : (cost r:ℝ) ≤ r.base := by exact_mod_cast h.2.1
  have hu : (10:ℝ)^8 * (r.base + (cost r:ℝ)) ≤ r.den := by exact_mod_cast h.2.2
  have ht : |∑ i ∈ range r.rest.length, ((r.rest.getD i 0:ℤ):ℝ) * tV x (i+1)| ≤ (cost r:ℝ) := by
    rw [cost,Nat.cast_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (abs_tV_le hx (i+1))
      (abs_nonneg ((r.rest.getD i 0:ℤ):ℝ))
  have e : (R.onevar 0).val x 0 0 = x := by simp
  simp only [remR,R.val_div _ _ h.1,R.val_add,R.val_int,R.val_sum,R.val_mul,cheb_val,e]
  exact ⟨div_nonneg (by linarith only [hl,(abs_le.mp ht).1]) hp.le,
    (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith only [hu,(abs_le.mp ht).2])⟩

theorem sound {w : Witness} (h : Valid (rest w) ∧ zero w = true)
    (t : ℝ) (ht : t ∈ Set.Icc (0.435:ℝ) 0.515) :
    0 ≤ (∑ m, fee w m t)/10 - poly (feePoly w) ((1000*t-475)/40) ∧
    (∑ m, fee w m t)/10 - poly (feePoly w) ((1000*t-475)/40) ≤ 1/10^8 := by
  let u := (1000*t-475)/40
  have hx : |u| ≤ 1 := by
    unfold u
    exact abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have eu : (R.onevar 0).val u 0 0 = u := by simp
  have et : (coordR (R.onevar 0)).val u 0 0 = t := by
    simp only [coordR,R.val_div _ _ (show 0 < 1000 by decide),R.val_add,R.val_mul,
      R.val_nat,Nat.cast_ofNat,eu]
    unfold u
    ring
  have he := ForcePlain.zero_sound (a:=totalR w (coordR (R.onevar 0)) -
    polyR (feePoly w) (R.onevar 0) - remR (rest w) (R.onevar 0)) h.2 u 0 0
  rw [R.val_sub,R.val_sub,total_val,et,poly_val,eu,sub_eq_zero] at he
  exact he.symm ▸ rem_bounds h.1 u hx

end T22.Two.FeeFit
