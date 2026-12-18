import T22.PriceChartTile
import T22.ParamSparseFast

/-! The binary routing program is an optimization of the broadcast
of an individual edge. Equality holds for arbitrary input words. -/
noncomputable section
namespace T22.Price.Chart.Batch.Tile
open CAP Finset
open Tri (Vec Input Weight)
open T22.Price.Chart.Affine (count)
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000

theorem masks (w : Bool) (a : Axis) (i : ℕ) :
    laneMask w a i = (laneMask w a 0) * 2^(64*stride w a*i) := by
  simp only [laneMask,Nat.mul_eq,Nat.mul_zero,Nat.shiftLeft_eq',Nat.shiftLeft_eq,
    pow_zero,mul_one,Nat.mul_assoc]

theorem address (w : Bool) (a : Axis) (u : Input) (i : ℕ) :
    ix w a u i = ix w a u 0 + 6*i := by
  simp only [ix,Nat.mul_eq,Nat.add_eq,Edge.index]
  omega

theorem scatter_eq (w : Bool) (a : Axis) (v : ℕ) (u : Input) :
    scatter w a v u = Rapid.lifted w a v u := by
  have h : 0 < stride w a := by cases w <;> fin_cases a <;> decide
  rw [scatter,keep,trim _ _ _ h,Rapid.lifted,Lanes.reduce_spec]
  simp only [Nat.mul_eq,Nat.shiftRight_eq,Nat.shiftRight_eq_div_pow,packSum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [bucket_ok w a _ i (mem_range.mp hi),slot_div,← address,masks w a i]
  ring

theorem lift_eq (w : Bool) (a : Axis) (v : ℕ) (u : Input) :
    lift w a v u = Rapid.liftN w a v u :=
  by rw [lift,scatter_eq]; rfl

theorem prices_eq (w : Bool) (a : Axis) (z d : Vec) :
    prices w a z d = Rapid.priceN w a z d :=
  by simp only [prices,Rapid.priceN,lift_eq]

theorem amount_eq (w : Bool) (g : Weight) :
    tally w g = Rapid.amount w g :=
  by rw [tally,prices_eq,prices_eq,prices_eq]; rfl

def check (w : Bool) (g : Weight) :=
  Rapid.small g && frcN (tally w g) fun x => Sparse.scan w g x 10 0 (count w)

theorem sound : Fast.Sound check :=
  fun {_ _} h => Rapid.check_ok (by simpa only [check,amount_eq,Rapid.check] using h)

end T22.Price.Chart.Batch.Tile
#print axioms T22.Price.Chart.Batch.Tile.sound
