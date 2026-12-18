import T22.LocalGenerators
import Mathlib.Analysis.InnerProductSpace.NormDet

/-! The signed transposition H(x,y,z) = (-z,y,-x) is a reflection of P s.
Composing it with any orientation-reversing orthogonal congruence yields a rotation. -/
noncomputable section
namespace T22
open Local

theorem det_H : LinearMap.det H.toLinearEquiv.toLinearMap = -1 :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hm (i j : Fin 3) :
      LinearMap.toMatrix b b H.toLinearEquiv.toLinearMap i j =
      H (EuclideanSpace.single j 1) i :=
    (LinearMap.toMatrix_apply _ _ _ i j).trans (by simp [b])
  (LinearMap.det_toMatrix b _).symm.trans (by simp [-LinearMap.det_toMatrix, Matrix.det_fin_three, hm, H_apply])

theorem correct_det {s : ℝ} {X : Config} (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 22))
    (h : ∀ i, X i = R (P s (σ i))) :
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 22)),
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧ ∀ i, X i = R (P s (σ i)) :=
  have hdet : |LinearMap.det R.toLinearEquiv.toLinearMap| = 1 :=
    (LinearMap.normDet_eq_abs_det _).symm.trans R.toLinearIsometry.normDet_eq_one
  ((abs_eq zero_le_one).mp hdet).elim
    (fun e => ⟨R, σ, e, h⟩)
    (fun e => ⟨H.trans R, σ.trans permH.symm,
      (LinearMap.det_comp R.toLinearEquiv.toLinearMap H.toLinearEquiv.toLinearMap).trans
        (by rw [e, det_H, neg_mul_neg, one_mul]),
      fun i => (h i).trans (congrArg R
        ((H_P s (permH.symm (σ i))).trans
          (congrArg (P s) (permH.apply_symm_apply (σ i)))).symm)⟩)

end T22
