import T22.PriceChartWindow
import T22.PriceChartSorted

noncomputable section
namespace T22.Price.Chart.Batch
open CAP CAP.Enum
open T22.Price.Chart.Affine (addr count)
open Tri (Weight)

def allHigh (w : Bool) (x : ℕ) := Nat.beq (Nat.land x (hi (count w))) (hi (count w))
def easy (w : Bool) (g : Weight) := small g && allHigh w (tally w g)

variable {g : Weight} {w : Bool}

theorem safe_all (h : Safe g) (u : allHigh w (tally w g) = true) : Tri.Valid g w :=
  have hf (i) (hi : i < count w) : (2^63+score w g i).toNat < 2^64 :=
    by have := h.range hi; omega
  have e := slots_bounds_of_and_hi 64 63 (count w) (2^63) (fun i => (2^63+score w g i).toNat)
    (by decide) (by decide) hf (by
      rw [← h.eq, ←ones_eq _ _ (by decide), show (2:ℕ)^64-2^63 = 2^63 by decide]
      exact Nat.beq_eq.mp u)
  fun i j k hx hy hz =>
    have he := (e (addr w i j k) (bounds hx hy hz).1).1
    h.closes hx hy hz (by rw [h.eq,slot_packSum _ _ _ hf,Nat.ble_eq]; exact he; exact (bounds hx hy hz).1)

theorem quick (e : easy w g = true) : Tri.Valid g w :=
  let ⟨s,t⟩ := Bool.and_eq_true_iff.mp e
  safe_all (safe s) t

end T22.Price.Chart.Batch
