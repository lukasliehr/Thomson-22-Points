import T22.ParamAffineCheck

namespace T22.Price.Chart.Affine
open CAP
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option Elab.async false

theorem width_certificate : ∀ w r k, testWidth w r k = true := by decide +kernel

theorem widths (w : Bool) (r : Fin 12) (k : Fin 5) :
    packed w r k < 2^(64 * count w) ∧
      ∀ n < count w, slot 64 (packed w r k) n < 2 * base k := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (width_certificate w r k)
  have he : packed w r k < 2^(64 * count w) := by
    simpa only [Nat.shiftLeft_eq',Nat.one_shiftLeft,Nat.mul_eq] using Nat.blt_eq.mp ha
  refine ⟨he,?_⟩
  rw [show 2 * base k = 2^bits k by unfold bits base; split <;> decide]
  refine slots_lt_of_and_hi _ _ _ _ (by unfold bits; split <;> decide) (fun _ _ => slot_lt _ _ _) ?_
  rw [packSum_slot _ _ _ he, ← ones_eq _ _ (by decide)]
  exact Nat.eq_of_beq_eq_true hb

theorem packedX : packSum 64 216 coordX = axisX := by decide +kernel
theorem packedY : packSum 64 216 coordY = axisY := by decide +kernel
theorem packedZ : packSum 64 216 coordZ = axisZ := by decide +kernel

end T22.Price.Chart.Affine
