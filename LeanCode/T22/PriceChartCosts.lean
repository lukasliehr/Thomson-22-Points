import T22.PriceChartNatural

/-! Reconcile the unrolled sums with the coefficient bounds and
rounding allowances. No conversion to a floating-point type occurs. -/
noncomputable section
namespace T22.Price.Chart.Batch.Rapid
open CAP Finset
open Tri (Index Vec Weight)
set_option maxHeartbeats 1800000

theorem addN_eq (f : Index → ℕ) : addN f = ∑ i, f i := by
  simp only [addN,Nat.add_eq,Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

theorem addZ_eq (f : Index → ℤ) : addZ f = ∑ i, f i := by
  simp only [addZ,show ∀ x y : ℤ, Int.add x y = x+y from fun _ _ => rfl,
    Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero,add_assoc]
  rfl

theorem norm_eq (v : Vec) : (norm v:ℤ) = mass v := by
  simp only [norm,mass,addN_eq,Lanes.add_spec,Nat.cast_sum,Int.natCast_natAbs]

theorem joint_eq (v : Vec) : (joint v:ℤ) = Tri.loss v Tri.jointError := by
  simp only [joint,addN_eq,Nat.cast_sum,Nat.mul_eq,Nat.cast_mul,Int.natCast_natAbs,
    Nat.blt_eq,Nat.cast_ite,Nat.cast_ofNat,Tri.loss,Tri.jointError]

theorem flat_fee (v : Vec) : Tri.loss v (fun _ => 4) = 4*mass v := by
  simp only [Tri.loss,mass,Lanes.add_spec,←sum_mul]
  ring

theorem fee_eq (g : Weight) : (fee g:ℤ) = Tri.errorCost g := by
  simp only [fee,Nat.add_eq,Nat.shiftLeft_eq',Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,norm_eq,joint_eq,Tri.errorCost,flat_fee]
  ring

theorem fixed_eq (g : Weight) : fixed g = Batch.constant g := by
  change g.fixed - (fee g:ℤ) = _
  rw [fee_eq]
  rfl

theorem small_ok {g : Weight} (h : small g = true) : Safe g := by
  have e := h
  simp only [small,Nat.ble_eq,Bool.and_eq_true] at e
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [edgeFits,← norm_eq]; omega
  · rw [edgeFits,← norm_eq]; omega
  · rw [edgeFits,← norm_eq]; omega
  · rw [Batch.admissible,← norm_eq]; omega
  · rw [← fixed_eq,← Int.natCast_natAbs]; omega

theorem dotN_eq (v : Vec) (f : Index → ℕ) :
    dotN v f = ∑ i, v i*(f i:ℤ) := by
  change (addN (fun i => (v i).toNat * f i):ℤ) -
    (addN (fun i => (-v i).toNat * f i):ℤ) = _
  simp only [addN_eq,Nat.cast_sum,Nat.cast_mul,←sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [←sub_mul,show ((v i).toNat:ℤ) - (-v i).toNat = v i by omega]

theorem direct_eq (n b : ℕ) (c : Index → ℕ) (v : Vec) :
    direct n b c v = packedZ n b c v := by
  change dotN v c - addZ v * ((b * ones 64 n:ℕ):ℤ) = _
  simp only [dotN_eq,addZ_eq,packedZ,dot_eq,repeatZ,Nat.cast_mul,mul_sub,sum_sub_distrib,← sum_mul]

end T22.Price.Chart.Batch.Rapid
