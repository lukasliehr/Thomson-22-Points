import T22.RankSigned

/-! The mixed kernels are symmetric. Evaluating one for each root instead
of two leaves the six signed force corrections exactly as before. -/
noncomputable section
namespace T22.Rank
open Sides Fraction
theorem Zonal.Q_swap (a b c : ℝ) : ∀ m, Zonal.Q m a b c = Zonal.Q m b a c
  | 0 => rfl
  | 1 => by simp only [Zonal.Q, mul_comm a b]
  | m+2 => by
    rw [Zonal.Q_step, Zonal.Q_step, Zonal.Q_swap a b c m, Zonal.Q_swap a b c (m+1),
      mul_comm a b, mul_comm (1-a^2) (1-b^2)]

theorem Sides.kernel_swap (x y : Side) (t : ℝ) :
    Sides.kernel x y t = Sides.kernel y x t :=
  congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      congrArg₂ (· * ·) (mul_comm _ _) (Zonal.Q_swap x.t y.t t _))

namespace Symbol

def combined (u v w : Symbol) :=
  -(lit Scalar.C₀).divBy (2^49) + (u.pair + v.pair + w.pair).divBy 20 +
    (u.bonus v w + v.bonus u w + w.bonus u v) -
    2*(u.kernel v w.t + u.kernel w v.t + v.kernel w u.t) +
    (u.adjustment v w + v.adjustment u w + u.adjustment w v + w.adjustment u v +
      v.adjustment w u + w.adjustment v u)

def compact (a b c : Band) := combined ⟨a,var 0⟩ ⟨b,var 1⟩ ⟨c,var 2⟩

theorem combined_val (x y z : ℝ) (u v w : Symbol) :
    val x y z (combined u v w) =
      Sides.slack (u.point x y z) (v.point x y z) (w.point x y z) := by
  simp only [combined, sub_val, add_val, neg_val, divBy_val _ _ _ _ (by decide : 0 < 2^49),
    divBy_val _ _ _ _ (by decide : 0 < 20), lit_val, pair_val, bonus_val, adjustment_val,
    mul_val, two_val, kernel_val, t_val, Nat.cast_pow, Nat.cast_ofNat, Sides.slack, mixed,
    Sides.term, Sides.kernel_swap (v.point x y z) (u.point x y z),
    Sides.kernel_swap (w.point x y z) (u.point x y z),
    Sides.kernel_swap (w.point x y z) (v.point x y z)]
  ring

theorem compact_val (x y z : ℝ) (a b c : Band) :
    val x y z (compact a b c) = Sides.slack (a.chart x) (b.chart y) (c.chart z) := by
  rw [compact, combined_val]
  simp [point, var_val]

theorem compact_bind {p : CAP.Bernstein.Params} {s n scale : ℕ} {a b c : Band} {h : ℕ}
    (tree : sign p s n)
    (hc : (negGram a b c h).agrees p n scale = true)
    (hs : (compact a b c).agrees p s scale = true) :
    Sides.Proven a b c (h/1000000) :=
  fun u v w hu hv hw hd =>
    let ⟨x,hx,ex⟩ := Band.to_chart hu
    let ⟨y,hy,ey⟩ := Band.to_chart hv
    let ⟨z,hz,ez⟩ := Band.to_chart hw
    have he : CAP.Bernstein.pEval p n x y z ≤ 0 :=
      (Fraction.agrees_sign hc x y z).2.mpr
        (by simpa only [negGram_val, ex, ey, ez, neg_nonpos] using! hd)
    have hf := (Fraction.agrees_sign hs x y z).1.mp (tree x y z hx hy hz he)
    by simpa only [compact_val, ex, ey, ez] using! hf

end Symbol
end T22.Rank
