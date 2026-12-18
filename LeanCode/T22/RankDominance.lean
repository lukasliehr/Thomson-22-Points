import T22.RankEnergy
import CAP.PSD.Dominant

/-!
# Integer matrix conditions for Section 5
The source uses a weak inequality for each diagonal margin. To apply the
strict Lean4CAP criterion, perturb the diagonal by an arbitrary positive
real and eliminate this perturbation on each quadratic form.
-/
noncomputable section
namespace T22.Rank

open scoped Matrix
open Matrix Finset

abbrev Raw := Matrix Label Label ℤ
def lift (A : Raw) : Table := A.map (Int.castRingHom ℝ)

def dominant (A : Raw) : Prop := ∀ i, (∑ j, if j = i then 0 else |A i j|) ≤ A i i

private theorem remove_eps (a b : ℝ) (hb : 0 ≤ b) (h : ∀ ε : ℝ, 0 < ε → 0 ≤ a + ε * b) :
    0 ≤ a :=
  le_of_not_gt fun hn =>
    let ε := -a / (b+1)
    have hd : 0 < b + 1 := by linarith
    have he : 0 < ε := div_pos (neg_pos.mpr hn) hd
    have h0 : ε * (b+1) = -a := div_mul_cancel₀ _ hd.ne'
    by linarith only [h0, he, h ε he]

theorem dominant.psd {A : Raw} (ha : dominant A) (hs : A.IsSymm) : PosSemidef (lift A) :=
  have hu (i j) : lift A i j = lift A j i := congrArg Int.cast (hs.apply j i)
  have hv (i) : (∑ j, if j = i then 0 else |lift A i j|) ≤ lift A i i := by
    simpa only [lift, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, apply_ite (fun z : ℤ => (z : ℝ)),
      Int.cast_zero, Int.cast_abs] using! (Int.cast_le (R := ℝ)).mpr (ha i)
  have hε (ε : ℝ) (he : 0 < ε) : PosDef (lift A + ε • (1 : Table)) :=
    CAP.PSD.posDef_of_dominant _ (fun i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hu i j, eq_comm (a := i) (b := j)])
      (fun i =>
        have hoff : (∑ j, if j = i then 0 else |(lift A + ε • (1 : Table)) i j|) =
                    (∑ j, if j = i then 0 else |lift A i j|) :=
          sum_congr rfl fun j _ => if hj : j = i then by simp [hj] else by simp [hj, Ne.symm hj]
        by rw [hoff]; simpa using! (hv i).trans_lt (lt_add_of_pos_right (lift A i i) he))
  PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; simp [hu i j]) (fun x =>
      have hb := (PosSemidef.one (n := Label) (R := ℝ)).dotProduct_mulVec_nonneg x
      remove_eps _ (star x ⬝ᵥ x) (by simpa using! hb)
        (fun ε he => by
          simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul] using!
              (hε ε he).posSemidef.dotProduct_mulVec_nonneg x))

theorem lift_symm {A : Raw} (h : A.IsSymm) : (lift A).IsSymm :=
  Matrix.ext fun i j => congrArg Int.cast (h.apply i j)

theorem lift_mul (A D : Raw) : lift (A * D) = lift A * lift D := Matrix.map_mul

theorem lift_smul (r : ℤ) (A : Raw) : lift (r • A) = (r : ℝ) • lift A :=
  Matrix.ext fun i j => by simp only [lift, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_mul]

theorem lift_add (A D : Raw) : lift (A + D) = lift A + lift D :=
  Matrix.ext fun i j => by simp [lift]

theorem lift_sub (A D : Raw) : lift (A - D) = lift A - lift D :=
  Matrix.ext fun i j => by simp [lift]

theorem lift_one : lift 1 = 1 := Matrix.map_one _ (by simp) (by simp)

theorem lift_diag (z : Label → ℤ) : lift (diagonal z) = diagonal (fun i => (z i : ℝ)) :=
  Matrix.ext fun i j => by simp [lift, Matrix.diagonal_apply, apply_ite (fun x : ℤ => (x : ℝ))]

theorem lift_transpose (A : Raw) : lift Aᵀ = (lift A)ᵀ := rfl

def lower (B : Raw) (h : ℤ) : Raw := B * Bᵀ - h • (1 : Raw)

def upper (B Z : Raw) (s h : ℤ) (z : Label → ℤ) : Raw :=
  h • diagonal z - B * (Z + s • (1 : Raw)) * Bᵀ

theorem lower_bound {B : Raw} {h : ℤ} (hl : dominant (lower B h)) :
    PosSemidef (lift B * (lift B)ᵀ - (h : ℝ) • (1 : Table)) :=
  have hs : (lower B h).IsSymm :=
    (Matrix.isSymm_mul_transpose_self B).sub (isSymm_one.smul h)
  by simpa only [lower, lift_mul, lift_sub, lift_smul, lift_one, lift_transpose] using! hl.psd hs

theorem upper_bound {B Z : Raw} {s h : ℤ} {z : Label → ℤ}
    (hu : dominant (upper B Z s h z)) (hz : Z.IsSymm) {r : ℝ} (hr : 0 ≤ r) :
    PosSemidef ((h : ℝ) • diagonal (fun i => r * z i) -
      lift B * (r • lift Z + (r * s) • (1 : Table)) * (lift B)ᵀ) :=
  have hp : (Z + s • (1 : Raw)).IsSymm := hz.add (isSymm_one.smul s)
  have hs : (upper B Z s h z).IsSymm :=
    ((isSymm_diagonal _).smul h).sub (by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hp.eq, Matrix.mul_assoc])
  have hx := (hu.psd hs).smul hr
  by
    simp only [upper, lift_sub, lift_mul, lift_smul, lift_add, lift_one, lift_transpose,
      lift_diag, smul_sub] at hx
    have hd : diagonal (fun i => r * z i) = r • diagonal (fun i => (z i : ℝ)) :=
      Matrix.ext fun i j => by simp [diagonal_apply, mul_ite]
    rw [hd, smul_comm (h : ℝ) r, mul_smul, ← smul_add, Matrix.mul_smul, Matrix.smul_mul]
    exact hx

end T22.Rank

