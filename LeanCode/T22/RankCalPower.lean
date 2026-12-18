import T22.RankCalData

/-! The chord substitution uses a degree-nine power expression in r².
Ten exact values suffice to check it against the stationary price. -/
noncomputable section
namespace T22.Price.Cal.Square
open Rank Rank.Scalar Rank.Direct CAP.Enum Finset
open Rank.Direct.Curve (Power)

def grid : Grid := ⟨2,-1,2⟩
def norm (v : Kind) : Grid :=
  ⟨2000000 - Kind.shift v.e,-1000000,Kind.width v.e⟩

theorem den_pos (v : Kind) : 0 < (norm v).den := by
  simp only [norm,Kind.width]; split <;> decide

theorem norm_eq (v : Kind) (w : ℝ) :
    (norm v).point w = Kind.arg v.e (grid.point w) := by
  simp only [norm,Kind.arg,grid,Grid.point,Kind.width]
  split <;> push_cast <;> ring

def price (v : Kind) (w : ℝ) := amount v (grid.point w)
theorem price_poly (v : Kind) : PolyFn 9 (price v) := by
  change PolyFn 9 (fun w => price v w)
  simpa only [price,amount_eq,norm_eq,div_eq_inv_mul] using!
    ((((eval9_poly (amountPoly v).left (norm v)).scale 8).add
       (eval9_poly (amountPoly v).right grid)).scale (8*2^98*21*10^7 : ℝ)⁻¹)

def den (v : Kind) : ℕ := Curve.S * (norm v).den^9 * grid.den^9
def num (v : Kind) (k : ℕ) : ℤ :=
  let u := norm v
  let f := amountPoly v
  8 * int9 f.left u k * (grid.den:ℤ)^9 + int9 f.right grid k * (u.den:ℤ)^9

theorem num_eq (v : Kind) (k : ℕ) : (num v k : ℝ) = den v * price v k :=
  have hg : 0 < grid.den := by decide
  by
    simp only [num,price,den,Int.cast_mul,Int.cast_add,Int.cast_natCast,
      Int.cast_pow,Int.cast_ofNat,Nat.cast_mul,Nat.cast_pow,int9_eq _ _ (den_pos v),
      int9_eq _ _ hg,norm_eq,amount_eq,Curve.S,Nat.cast_ofNat]
    ring

def test (p : Power) (v : Kind) :=
  Nat.ble 1 p.d &&
    allBelow (fun k => (den v:ℤ)*p.eval k == p.d*num v k) 10

theorem correct {p : Power} {v : Kind} (ht : test p v = true) (r : ℝ) :
    eval9 p.coeff (r^2) = p.d * amount v (1-r^2/2) :=
  have hd : 0 < (den v:ℝ) := Nat.cast_pos.mpr (by
    have h := den_pos v
    unfold den Curve.S grid
    positivity)
  have h₁ : PolyFn 9 (eval9 p.coeff) :=
    poly_sum (f := fun i x => (p.coeff i:ℝ)*x^i) 10
      (fun i hi => ((PolyFn.variable.power i).raise (Nat.le_of_lt_succ hi)).scale _)
  have he (k : ℕ) (hk : k < 10) :
      eval9 p.coeff k = p.d * price v k :=
    have ein := congrArg (fun z : ℤ => (z:ℝ))
      (eq_of_beq ((allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp ht).2 k hk))
    have he' : (den v:ℝ)*eval9 p.coeff k = p.d * ((den v:ℝ)*price v k) := by
      simpa only [Int.cast_mul,Int.cast_natCast,num_eq,Power.eval_eq] using! ein
    mul_left_cancel₀ hd.ne' (he'.trans (mul_left_comm _ _ _))
  have eq := h₁.agree ((price_poly v).scale p.d) he (r^2)
  have hg : grid.point (r^2) = 1-r^2/2 := by norm_num [grid,Grid.point]; ring
  by simpa only [price,hg] using! eq

end T22.Price.Cal.Square
