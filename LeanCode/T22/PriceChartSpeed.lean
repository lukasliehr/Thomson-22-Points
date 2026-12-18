import T22.PriceChartCosts
import T22.ParamSparse

/-! The faster evaluator has the same high bits and the same missing
boxes as the signed comparison, even for a negative correction. -/
noncomputable section
namespace T22.Price.Chart.Batch.Rapid
open CAP Finset
open Tri (Vec Index Weight Input)
open T22.Price.Chart.Affine (count)
set_option maxHeartbeats 1300000
set_option maxRecDepth 13000

theorem lift_eq (w : Bool) (a : Axis) (v : ℕ) (u : Input) :
    liftN w a v u = repeatAxis w a (fun i => take v (ix w a u i)) := by
  have h : (lifted w a v u:ℤ) = repeatAxis w a (fun i => (slot 64 v (ix w a u i):ℤ)) :=
    by simp only [lifted,Nat.mul_eq,repeatAxis,Lanes.reduce_spec,Nat.cast_sum,Nat.cast_mul]
  change (lifted w a v u:ℤ) - _ = _
  rw [h,repeat_eq,repeat_eq,← seq_const,← seq_sub]
  rfl

theorem recover (n : ℕ) (x y : ℤ) :
    shifted n (pick n x y) = lesser n (shifted n x) (shifted n y) := by
  rw [shifted,pick,sub_add_cancel,Int.toNat_natCast]

theorem minimum_eq (n : ℕ) (u : Input → ℤ) : minimum n u = six n u := by
  rw [six,pick,recover,recover,recover,recover]
  rfl

theorem scalar_eq (z : Vec) : scalarN z = Batch.words z := by
  rw [scalarN,direct_eq]
  rfl

theorem direction_eq (w : Bool) (a : Axis) (d : Vec) :
    direction w a d = Batch.slopeWord w a d := by
  rw [direction,direct_eq]
  rfl

theorem lead_eq (w : Bool) (d : Vec) : lead w d = Batch.baseWord w d := by
  rw [lead,direct_eq]
  rfl

theorem price_eq (w : Bool) (a : Axis) (z d : Vec) : priceN w a z d = Batch.prices w a z d :=
  by simp only [priceN,minimum_eq,lift_eq,scalar_eq,direction_eq,Batch.prices]

theorem amount_eq (w : Bool) (g : Weight) : amount w g = Batch.tally w g := by
  rw [amount,price_eq,price_eq,price_eq,lead_eq,fixed_eq]
  rfl

def check (w : Bool) (g : Weight) :=
  small g && frcN (amount w g) fun x => Sparse.scan w g x 10 0 (count w)

theorem check_ok {w : Bool} {g : Weight} (h : check w g = true) : Tri.Valid g w :=
  let ⟨hs,he⟩ := Bool.and_eq_true_iff.mp h
  have e := small_ok hs
  have sm : Batch.small g = true :=
    by simp only [Batch.small,Bool.and_eq_true,decide_eq_true_eq]
       exact ⟨⟨⟨⟨e.a,e.b⟩,e.c⟩,e.d⟩,e.f⟩
  Sparse.check_ok (Bool.and_eq_true_iff.mpr ⟨sm,by rw [amount_eq] at he; exact he⟩)

end T22.Price.Chart.Batch.Rapid
#print axioms T22.Price.Chart.Batch.Rapid.check_ok
