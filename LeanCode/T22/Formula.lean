import T22.Gram

noncomputable section
open scoped RealInnerProductSpace
namespace T22
namespace Spectrum

set_option maxHeartbeats 2000000

theorem v_sq : v ^ 2 = 1 / 3 :=
  (inv_pow (Real.sqrt 3) 2).trans ((congrArg Inv.inv
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))).trans (one_div _).symm)

theorem u_sq (s : ℝ) : (2 + s ^ 2) * u s ^ 2 = 1 :=
  let h := add_pos_of_pos_of_nonneg (zero_lt_two : (0 : ℝ) < 2) (sq_nonneg s)
  congrArg ((2 + s ^ 2) * ·) ((inv_pow (Real.sqrt (2 + s ^ 2)) 2).trans
    (congrArg Inv.inv (Real.sq_sqrt h.le))) |>.trans (mul_inv_cancel₀ h.ne')

theorem diagonal : ∀ i : Fin 22, code (i,i) = (1,0,0,0,0) ∨
    code (i,i) = (3,0,0,0,2) ∨ code (i,i) = (2,0,1,2,0) := by decide +kernel

theorem unit (s : ℝ) (i : Fin 22) : ‖P s i‖ = 1 :=
  have h : value s (code (i,i)) = 1 :=
    (diagonal i).elim
      (fun e => by norm_num [e,value])
      (fun h' => h'.elim (fun e => by norm_num [e,value,v_sq])
        (fun e => by simpa [e,value] using u_sq s))
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    ((real_inner_self_eq_norm_sq _).symm.trans ((gram s i i).trans (h.trans (one_pow 2).symm)))

theorem inverse (s : ℝ) (i j : Fin 22) :
    ‖P s i - P s j‖⁻¹ = cost s (code (i,j)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, unit s, unit s, gram,
    show ∀ x : ℝ, 1 ^ 2 - 2*x + 1 ^ 2 = 2 - 2*x from fun x => by ring, cost]

theorem pairs_nodup : pairs.Nodup :=
  List.Nodup.filter _ ((List.nodup_finRange 22).product (List.nodup_finRange 22))

theorem pairs_set : pairs.toFinset =
    Finset.univ.filter (fun ij : Fin 22 × Fin 22 => ij.1 < ij.2) := by
  ext ⟨i,j⟩
  simp [pairs]

theorem restricted_energy (s : ℝ) :
    (census.map (cost s)).sum = F s := by
  rw [← (census_eq.map (cost s)).sum_eq, List.map_map, ← List.sum_toFinset _ pairs_nodup,
      pairs_set, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Function.comp_apply, ← inverse s]
  rfl

theorem census_sum (s : ℝ) : (census.map (cost s)).sum = reduced s := by
  simp only [census, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, cost, value, reduced, show (Real.sqrt 3)⁻¹ = v from rfl,
    show (Real.sqrt (2+s^2))⁻¹ = u s from rfl]
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, v_sq,
    mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero, pow_zero, pow_one, neg_mul]
  rw [show (-2:ℝ) + -s = -(2+s) by ring, neg_mul, neg_mul,
    show (-2:ℝ) + s^2 = s^2 - 2 by ring, neg_div, sub_eq_add_neg (2:ℝ) s,
    sub_eq_add_neg (1:ℝ) (2*s)]

end Spectrum
theorem energy_formula (s : ℝ) : F s = reduced s :=
  (Spectrum.restricted_energy s).symm.trans (Spectrum.census_sum s)

end T22
