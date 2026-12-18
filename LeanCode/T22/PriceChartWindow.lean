import T22.PriceChartScore

/-! The three packed minima and the remaining constants fit below
2^63 in absolute value. One high bit per slot then identifies every
box where the affine test needs a stronger bound. -/
noncomputable section
namespace T22.Price.Chart.Batch
open Finset CAP
open T22.Price.Chart.Affine (addr count)
open Tri (Weight Input)
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

structure Safe (g : Weight) : Prop where
  a : edgeFits g.a
  b : edgeFits g.b
  c : edgeFits g.c
  d : admissible g.d
  f : |constant g| ≤ 2^61

def small (g : Weight) :=
  decide (mass g.a ≤ 2^32) && decide (mass g.b ≤ 2^32) && decide (mass g.c ≤ 2^32) &&
  decide (mass g.d ≤ 6*2^30) && decide (|constant g| ≤ 2^61)

def tally (w : Bool) (g : Weight) :=
  let n := count w
  (repeatZ n (2^63+constant g) + baseWord w g.d +
    prices w 0 g.a g.d + prices w 1 g.b g.d + prices w 2 g.c g.d).toNat

variable {g : Weight} {w : Bool} {n : ℕ}

theorem safe (h : small g = true) : Safe g :=
  by
    simp only [small,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem least_bounded {R : ℤ} {f : Input → ℤ} (h : ∀ i, |f i| ≤ R) :
    |least f| ≤ R :=
  have m {x y : ℤ} (hx : |x| ≤ R) (hy : |y| ≤ R) : |min x y| ≤ R :=
    (min_choice x y).elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
  m (m (m (h 0) (h 1)) (m (h 2) (h 3))) (m (h 4) (h 5))

theorem Safe.range (h : Safe g) (hn : n < count w) :
    0 ≤ 2^63+score w g n ∧ 2^63+score w g n < 2^64 :=
  have x := abs_le.mp (least_bounded (candidate_bound h.d h.a hn 0))
  have y := abs_le.mp (least_bounded (candidate_bound h.d h.b hn 1))
  have z := abs_le.mp (least_bounded (candidate_bound h.d h.c hn 2))
  have lo := abs_le.mp (anchor_bound h.d hn)
  have hc := abs_le.mp h.f
  by unfold score smallest; omega

theorem Safe.eq (h : Safe g) (w : Bool) :
    tally w g = packSum 64 (count w) (fun j => (2^63+score w g j).toNat) := by
  have e :
      repeatZ (count w) (2^63+constant g) + baseWord w g.d +
        prices w 0 g.a g.d + prices w 1 g.b g.d + prices w 2 g.c g.d =
      seq (count w) (fun j => 2^63+score w g j) := by
    rw [base_eq, prices_eq h.d h.a,prices_eq h.d h.b,prices_eq h.d h.c,← seq_const,
      ← seq_add,← seq_add,← seq_add,← seq_add]
    exact seq_eq fun i _ => by simp only [score,add_assoc]
  rw [tally,e,seq_toNat (fun _ hn => (h.range hn).1)]

theorem Safe.read (h : Safe g) (hn : n < count w) :
    (slot 64 (tally w g) n:ℤ) = 2^63+score w g n := by
  have hf (i) (hi : i < count w) : (2^63+score w g i).toNat < 2^64 :=
    by have := h.range hi; omega
  rw [h.eq,slot_packSum _ _ _ hf _ hn,Int.toNat_of_nonneg (h.range hn).1]

theorem Safe.closes (h : Safe g) {i j k : ℕ} (hi : i < Fit.count w false)
    (hj : j < Fit.count false w) (hk : k < Fit.count false w)
    (ok : Nat.ble (2^63) (slot 64 (tally w g) (addr w i j k)) = true) :
    Tri.Nonneg (Tri.panel g w i j k) :=
  have hs := (h.read (bounds hi hj hk).1)
  have hp := Nat.ble_eq.mp ok
  Tri.by_coeff fun a b c =>
    (show 0 ≤ score w g (addr w i j k) from by omega).trans (score_bound g hi hj hk a b c)

end T22.Price.Chart.Batch
