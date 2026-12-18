import T22.LocalBoostPSD
import T22.LocalBoostSum

/-! The positive block bounds all pairwise linear terms simultaneously.
Only six coordinates enter each linear functional. -/
noncomputable section
namespace T22.Boost
open Matrix Finset
open scoped RealInnerProductSpace

def unitRow (i : Label) (x : V) : EVec :=
  fun r => if (unstack r).1 = i then x (unstack r).2 else 0

theorem unit_dot (i : Label) (x : V) (v : EVec) :
    unitRow i x ⬝ᵥ v = ∑ k, x k * v (idx i k) :=
  let f := fun a : Label × Fin 3 => (if a.1 = i then x a.2 else 0) * v (unstack.symm a)
  calc
    _ = ∑ r, f (unstack r) := sum_congr rfl fun r _ => by
      simp only [unitRow, f, Equiv.symm_apply_apply]
    _ = ∑ a, f a := Equiv.sum_comp unstack f
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [f, idx, ite_mul]

theorem unit_form (i j : Label) (x y : V) :
    unitRow i x ⬝ᵥ M *ᵥ unitRow j y = localPiece i j x y :=
  have he (k : Fin 3) :
      (M *ᵥ unitRow j y) (idx i k) = ∑ l, M (idx i k) (idx j l) * y l :=
    (dotProduct_comm _ _).trans ((unit_dot j y (M (idx i k))).trans
      (sum_congr rfl fun _ _ => mul_comm _ _))
  by simp only [unit_dot, he, mul_sum, localPiece]

theorem unit_linear (i : Label) (x : V) (d : Config) :
    unitRow i x ⬝ᵥ stack d = ⟪x,d i⟫ := by
  simp [unit_dot, idx, stack, PiLp.inner_apply, mul_comm]

def pairGrad (X : Config) (i j : Label) : EVec := unitRow i (X j) + unitRow j (X i)

theorem pair_form (X : Config) (i j : Label) :
    pairGrad X i j ⬝ᵥ M *ᵥ pairGrad X i j = leverage X i j := by
  simp only [pairGrad, mulVec_add, add_dotProduct, dotProduct_add, unit_form, leverage]
  ring

theorem pair_linear (X d : Config) (i j : Label) :
    pairGrad X i j ⬝ᵥ stack d = ⟪X i,d j⟫ + ⟪X j,d i⟫ := by
  rw [pairGrad, add_dotProduct, unit_linear, unit_linear, add_comm]

variable {X d : Config}

theorem block_nonneg (h : Inside X) (x y : EVec) :
    0 ≤ (x ⬝ᵥ adjusted false X *ᵥ x + x ⬝ᵥ y) + (y ⬝ᵥ x + y ⬝ᵥ M *ᵥ y) :=
  have hp := big_nonneg h (Sum.elim x y ∘ embed.symm)
  by simpa only [big, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, comp_equiv_dotProduct_comp_equiv, fromBlocks_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, sumElim_dotProduct_sumElim, dotProduct_add]
      using hp

private theorem signed_disc (A L C T : ℝ) (ht : 0 < T) (ha : A ≤ T)
    (h : 0 ≤ ((-L) * (-L * A) + T * (-L * L)) + (-L * (T * L) + T * (T * C))) :
    L^2 ≤ T*C :=
  (mul_le_mul_iff_right₀ ht).mp (by linarith only [h, mul_le_mul_of_nonneg_right ha (sq_nonneg L)])

theorem schur (h : Inside X) (x y : EVec) {T : ℝ} (ht : 0 < T)
    (ha : x ⬝ᵥ adjusted false X *ᵥ x ≤ T) : (y ⬝ᵥ x)^2 ≤ T*(y ⬝ᵥ M *ᵥ y) :=
  have hp := block_nonneg h ((-(y ⬝ᵥ x)) • x) (T • y)
  signed_disc _ _ _ _ ht ha (by simpa only [mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_comm x y] using hp)

theorem adjusted_upper (b : Bool) (hx : admissible X) (hz : admissible (X+d))
    (hs : Stationary X) (hg : Local.Gauge X d) (he : EnvelopeOK b X d)
    (hr : ∑ i, ‖d i‖^2 ≤ (21/1000:ℝ)^2) (hen : energy (X+d) ≤ energy X) :
    stack d ⬝ᵥ adjusted b X *ᵥ stack d ≤
      (if b then 0 else 3/20) * (∑ i, ‖d i‖^2) :=
  have hq := energy_lower hx hz hs hg he
  have hd : 0 ≤ ∑ i, ‖d i‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  by
    simp only [adjusted, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, stack_norm]
    linarith only [hq, hen, mul_le_mul_of_nonneg_right hr hd]

theorem fine_ok (h : Inside X) (hx : admissible X) (hz : admissible (X+d))
    (hs : Stationary X) (hg : Local.Gauge X d)
    (hr : ∑ i, ‖d i‖^2 ≤ (21/1000:ℝ)^2) (hen : energy (X+d) ≤ energy X) :
    EnvelopeOK true X d :=
  have ha := adjusted_upper false hx hz hs hg (coarse_ok hx hz hr) hr hen
  have hp : stack d ⬝ᵥ adjusted false X *ᵥ stack d ≤ 3/20 * (21/1000)^2 :=
    ha.trans (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 3/20))
  fun i j hij =>
    have hl := schur h (stack d) (pairGrad X i j) (by norm_num) hp
    have hlin : -(⟪X i,d j⟫ + ⟪X j,d i⟫) ≤ Real.sqrt (3/20 * (21/1000)^2 * leverage X i j) :=
      Real.le_sqrt_of_sq_le (by simpa only [neg_sq, pair_form, pair_linear] using hl)
    have hq := (abs_le.mp (abs_real_inner_le_norm (d i) (d j))).1
    show -(Real.sqrt (3/20 * (21/1000)^2 * leverage X i j) + (21/1000)^2/2) ≤ _ from
      by linarith only [hlin, hq, radius_pair hr hij.ne, sq_nonneg (‖d i‖-‖d j‖)]

theorem aligned_zero (h : Inside X) (hx : admissible X) (hz : admissible (X+d))
    (hs : Stationary X) (hg : Local.Gauge X d)
    (hr : ∑ i, ‖d i‖^2 ≤ (21/1000:ℝ)^2) (hen : energy (X+d) ≤ energy X) :
    d = 0 :=
  have h₁ := adjusted_upper true hx hz hs hg (fine_ok h hx hz hs hg hr hen) hr hen
  have h₂ := fine_lower h (stack d)
  have hl : 1/100000 * (∑ i, ‖d i‖^2) ≤ 0 := by
    simpa only [stack_norm, if_true, zero_mul] using h₂.trans h₁
  have hd : (∑ i, ‖d i‖^2) = 0 := le_antisymm (by linarith only [hl])
    (sum_nonneg fun _ _ => sq_nonneg _)
  funext fun i => norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖d i‖)).mp hd i (mem_univ i)))

end T22.Boost
