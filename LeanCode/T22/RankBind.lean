import T22.RankRender

/-! The packed constraint and the packed slack must agree with the
actual determinant and comparison at the same three coordinates. -/
noncomputable section
namespace T22.Rank
open CAP.Bernstein Sides Fraction

def Fraction.agrees (f : Fraction) (p : Params) (data scale : ℕ) : Bool :=
  let g := Nat.gcd f.den scale
  let c := f.den/g
  let d := scale/g
  Nat.ble 1 c && f.liftOk p data c d

theorem Fraction.agrees_sign {f : Fraction} {p : Params} {data scale : ℕ}
    (h : f.agrees p data scale = true) (x y z : ℝ) :
    (0 ≤ pEval p data x y z ↔ 0 ≤ val x y z f) ∧
    (pEval p data x y z ≤ 0 ↔ val x y z f ≤ 0) :=
  let g := Nat.gcd f.den scale
  let c := f.den/g
  let d := scale/g
  let ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hd,hv⟩ := Bool.and_eq_true_iff.mp hl
  have h₁ : (0:ℝ) < c := by exact_mod_cast (show 0 < c from Nat.le_of_ble_eq_true hc)
  have h₂ : (0:ℝ) < d := by exact_mod_cast (show 0 < d from Nat.le_of_ble_eq_true hd)
  have h₃ : (0:ℝ) < f.den := Nat.cast_pos.mpr f.pos
  have eq : (d:ℝ) * f.num.value x y z = c * pEval p data x y z := by
    simpa only [Symbolic.Poly.Expr.v_mul, Symbolic.Poly.Expr.v_lit] using!
       Symbolic.Poly.check_sound hv x y z
  ⟨by rw [val, le_div_iff₀ h₃, zero_mul, ← mul_nonneg_iff_of_pos_left h₁,
       ← eq, mul_nonneg_iff_of_pos_left h₂],
   by rw [val, div_le_iff₀ h₃, zero_mul, ← mul_le_mul_iff_right₀ h₁,
       ← eq, mul_zero, ← mul_zero (d:ℝ), mul_le_mul_iff_right₀ h₂, mul_zero]⟩

namespace Symbol

def negGram (a b c : Band) (h : ℕ) : Fraction :=
  let r := (lit h).divBy 1000000
  let u := Fraction.chart a (var 0) - r
  let v := Fraction.chart b (var 1) - r
  let w := Fraction.chart c (var 2) - r;
  -((1-r)*(1-r)*(1-r) + 2*u*v*w - (1-r)*(u*u+v*v+w*w))

theorem negGram_val (a b c : Band) (h : ℕ) (x y z : ℝ) :
    val x y z (negGram a b c h) =
      -Sides.det (h/1000000) (a.chart x).t (b.chart y).t (c.chart z).t := by
  simp [negGram, Sides.det, neg_val, sub_val, add_val, mul_val, lit_val, one_val, two_val,
    chart_val, var_val, divBy_val _ _ _ _ (by decide : 0 < 1000000), pow_succ]

def sign (p : Params) (s n : ℕ) :=
  ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
   pEval p n x y z ≤ 0 → 0 ≤ pEval p s x y z

theorem bind {p : Params} {s n scale : ℕ} {a b c : Band} {h : ℕ}
    (tree : sign p s n)
    (hc : (negGram a b c h).agrees p n scale = true)
    (hs : (slack a b c).agrees p s scale = true) :
    Sides.Proven a b c (h/1000000) :=
  fun u v w hu hv hw hd =>
    let ⟨x,hx,ex⟩ := Band.to_chart hu
    let ⟨y,hy,ey⟩ := Band.to_chart hv
    let ⟨z,hz,ez⟩ := Band.to_chart hw
    have he : pEval p n x y z ≤ 0 :=
      (Fraction.agrees_sign hc x y z).2.mpr
        (by simpa only [negGram_val, ex, ey, ez, neg_nonpos] using! hd)
    have hf := (Fraction.agrees_sign hs x y z).1.mp (tree x y z hx hy hz he)
    by simpa only [slack_val, ex, ey, ez] using! hf

end Symbol
end T22.Rank
