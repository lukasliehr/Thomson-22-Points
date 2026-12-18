import T22.RankTiltSum
import T22.RankQuick

/-! Shifted power expansion for the alternative rank scale. -/
noncomputable section
namespace T22.Rank.Direct.Tilted
open Scalar CAP.Enum Finset Curve

structure Kind where
  v : Scalar.Kind
  u : ℕ
  w : ℕ

def amountPoly (r : Kind) := Site.poly Tilt.siteData r.v (4*r.v.i+r.u) (4*r.v.j+r.w)
def amount (r : Kind) (t : ℝ) := Site.price Tilt.siteData r.v (4*r.v.i+r.u) (4*r.v.j+r.w) t / 250

theorem amount_eq (v : Kind) (t : ℝ) :
    amount v t = (8 * eval9 (amountPoly v).left (Scalar.Kind.arg v.v.e t) +
      eval9 (amountPoly v).right t) / (8 * 2^81 * 21 * 10^7) := by
  simp only [amount, Site.price, amountPoly, PolynomialPair.value, priceDen, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  ring

def normalized (v : Kind) := Curve.normalized v.v
theorem den_pos (v : Kind) : 0 < (normalized v).den := Curve.den_pos v.v
theorem normalized_eq (v : Kind) (w : ℝ) :
    (normalized v).point w = Scalar.Kind.arg v.v.e (grid.point w) := Curve.normalized_eq _ _

def valueAt (v : Kind) (a : ℕ) (w : ℝ) :=
  2^38 * ((a:ℝ) * amount v (grid.point w) - (grid.point w)^2)

theorem valueAt_poly (v : Kind) (a : ℕ) : PolyFn 9 (valueAt v a) :=
  have h : PolyFn 9 (fun w => amount v (grid.point w)) := by
    simpa only [amount_eq, normalized_eq, div_eq_inv_mul] using!
      ((((eval9_poly (amountPoly v).left (normalized v)).scale 8).add
         (eval9_poly (amountPoly v).right grid)).scale (8 * 2^81 * 21 * 10^7 : ℝ)⁻¹)
  ((h.scale a).sub ((grid.poly.power 2).raise (by decide : 2 ≤ 9))).scale _

def S : ℕ := 8*2^81*21*10^7
def den (v : Kind) : ℕ := S * (normalized v).den^9 * grid.den^9

def num (v : Kind) (a k : ℕ) : ℤ :=
  let u := normalized v
  let f := amountPoly v
  2^38 * ((a:ℤ) * (8 * int9 f.left u k * (grid.den:ℤ)^9 +
      int9 f.right grid k * (u.den:ℤ)^9) -
     grid.num k ^ 2 * (S:ℤ) * (u.den:ℤ)^9 * (grid.den:ℤ)^7)

theorem num_eq (v : Kind) (a k : ℕ) : (num v a k : ℝ) = den v * valueAt v a k :=
  have hg : 0 < grid.den := by decide
  have hn : (grid.num k : ℝ) = grid.point k * grid.den := by simp [grid, Grid.num, Grid.point]
  by
    simp only [num, valueAt, den, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast,
      Int.cast_pow, Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, int9_eq _ _ (den_pos v),
      int9_eq _ _ hg, hn, normalized_eq, amount_eq, S, Nat.cast_ofNat]
    ring

def powerTest (p : Power) (v : Kind) (a : ℕ) :=
  Nat.ble 1 p.d &&
    allBelow (fun k => (den v:ℤ)*p.eval k == p.d*num v a k) 10

theorem powerSound {p : Power} {v : Kind} {a : ℕ} (ht : powerTest p v a = true) (t : ℝ) :
    eval9 p.coeff (1024*t+1024) = p.d * (2^38 * ((a:ℝ)*amount v t - t^2)) :=
  have hd : 0 < (den v:ℝ) := Nat.cast_pos.mpr (by
    have h := den_pos v
    unfold den S grid
    positivity)
  have h₁ : PolyFn 9 (eval9 p.coeff) :=
    poly_sum (f := fun i x => (p.coeff i:ℝ)*x^i) 10
      (fun i hi => ((PolyFn.variable.power i).raise (Nat.le_of_lt_succ hi)).scale _)
  have he (k : ℕ) (hk : k < 10) :
      eval9 p.coeff k = p.d * valueAt v a k :=
    have ein := congrArg (fun z : ℤ => (z:ℝ))
      (eq_of_beq ((allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp ht).2 k hk))
    have he' : (den v:ℝ)*eval9 p.coeff k = p.d * ((den v:ℝ)*valueAt v a k) := by
      simpa only [Int.cast_mul,Int.cast_natCast,num_eq, Power.eval_eq] using! ein
    mul_left_cancel₀ hd.ne' (he'.trans (mul_left_comm _ _ _))
  have eq := h₁.agree ((valueAt_poly v a).scale p.d) he (1024*t+1024)
  have hg : grid.point (1024*t+1024) = t := by norm_num [grid,Grid.point]
  by simpa only [valueAt, hg] using! eq

end T22.Rank.Direct.Tilted
