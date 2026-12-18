import T22.RankExpression

/-! Real meaning of each operation used to generate the three-dimensional
certificate polynomials. The same formula is used in all four domains. -/
noncomputable section
namespace T22.Rank
open Fraction Scalar TripleSum Sides

structure Symbol where
  band : Band
  u : Fraction

namespace Symbol

def point (x y z : ℝ) (s : Symbol) := s.band.chart (val x y z s.u)
def e (s : Symbol) := s.band.mesh.toNat
def t (s : Symbol) := Fraction.chart s.band s.u
def axis (s : Symbol) := Fraction.nativeCoord s.band s.u
def arg (s : Symbol) := 2*s.axis-1
def order0 (s : Symbol) (r : ℕ) :=
  (series s.arg (fun k => rSlot s.e k r) 10).divBy (2^49)
def angular (s : Symbol) (m r : ℕ) : Fraction :=
  let start := if s.e = 0 then 0 else nNonedge m
  let count := if s.e = 0 then nNonedge m else TripleSum.width m - nNonedge m
  if r < TripleSum.width m then
    (series s.arg (fun k => digit (packed m) 64 ((start+k)*TripleSum.width m+r)) count).divBy (2^49)
  else 0

def kernel (s b : Symbol) (w : Fraction) :=
  Fraction.total (fun r => s.order0 r * b.order0 r) 16 +
  Fraction.total (fun m =>
    Fraction.total (fun r => s.angular (m+1) r * b.angular (m+1) r) 16 *
        (recQ s.t b.t w m).2) 12

def bonus (s b c : Symbol) :=
  (series s.arg (fixed.share s.e (b.e+c.e)) 10).divBy (2^49) +
    (lit (loss (s.e+(b.e+c.e)))).divBy (3 * 2^39 * 10^7)

def pair (s : Symbol) :=
  native (basis s.band.mesh).h s.axis - 2 * s.kernel s 1 - 2 * zonals s.t

def adjustment (s b c : Symbol) :=
  (c.t - s.t*b.t) * native (basis s.band.mesh).st s.axis *
    native (basis b.band.mesh).q b.axis -
    Fraction.scaled (row s.band.mesh).cap (row s.band.mesh).d *
    Fraction.scaled (row b.band.mesh).err (row b.band.mesh).d

def term (s b c : Symbol) := s.kernel b c.t - s.adjustment b c

def expression (s b c : Symbol) :=
  -(lit C₀).divBy (2^49) + (s.pair + b.pair + c.pair).divBy 20 +
    (s.bonus b c + b.bonus s c + c.bonus s b) -
    (s.term b c + b.term s c + s.term c b + c.term s b + b.term c s + c.term b s)

def slack (a b c : Band) :=
  expression ⟨a,var 0⟩ ⟨b,var 1⟩ ⟨c,var 2⟩

variable (x y z : ℝ)

theorem t_val (s : Symbol) : val x y z s.t = (s.point x y z).t := chart_val _ _ _ _ _
theorem arg_val (s : Symbol) :
    val x y z s.arg = Kind.arg s.e (s.point x y z).t := by
  rw [arg, sub_val, mul_val, two_val, one_val, axis, nativeCoord_val, e, point, Band.arg_eq]

theorem order0_val (s : Symbol) (r : ℕ) :
    val x y z (s.order0 r) = phi (s.point x y z).e.toNat (s.point x y z).t r := by
  simp only [order0, divBy_val _ _ _ _ (by decide : 0 < 2^49), series_val, arg_val,
    Nat.cast_pow, Nat.cast_ofNat, phi]
  rfl

theorem angular_val (s : Symbol) (m r : ℕ) :
    val x y z (s.angular m r) = TripleSum.angular m r (s.point x y z).e.toNat (s.point x y z).t := by
  change _ = TripleSum.angular m r s.e _
  by_cases h : r < TripleSum.width m
  · simp only [angular, TripleSum.angular, if_pos h, divBy_val _ _ _ _ (by decide : 0 < 2^49),
      series_val, arg_val, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [angular, TripleSum.angular, if_neg h, zero_val]

theorem kernel_val (s b : Symbol) (w : Fraction) :
    val x y z (s.kernel b w) = Sides.kernel (s.point x y z) (b.point x y z) (val x y z w) := by
  rw [kernel, add_val, total_range, total_val]
  simp only [total_val, mul_val, order0_val, angular_val, (recQ_val _ _ _ _ _ _ _).2, t_val,
     Sides.kernel, Finset.sum_mul]

theorem bonus_val (s b c : Symbol) :
    val x y z (s.bonus b c) = (s.point x y z).bonus (b.point x y z) (c.point x y z) := by
  simp only [bonus, add_val, divBy_val _ _ _ _ (by decide : 0 < 2^49),
    divBy_val _ _ _ _ (by decide : 0 < 3 * 2^39 * 10^7), lit_val, series_val, arg_val,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Side.bonus, Input.shareValue, Scalar.cheb]
  rfl

theorem pair_val (s : Symbol) :
    val x y z s.pair = Sides.pair (s.point x y z) := by
  simp only [pair, sub_val, mul_val, two_val, kernel_val, one_val, native_val, axis,
    nativeCoord_val, ← pot_eq, zonals_val, t_val, Sides.pair]
  rfl

theorem adjustment_val (s b c : Symbol) :
    val x y z (s.adjustment b c) =
     Sides.correction (s.point x y z) (b.point x y z) (c.point x y z) := by
  simp only [adjustment, sub_val, mul_val, native_val, axis, nativeCoord_val, t_val,
    ← st_eq, ← deriv_eq, scaled_val _ _ _ _ (denominator_pos _)]
  rfl

theorem term_val (s b c : Symbol) :
    val x y z (s.term b c) = Sides.term (s.point x y z) (b.point x y z) (c.point x y z) := by
  rw [term, sub_val, kernel_val, adjustment_val, t_val, Sides.term]

theorem expression_val (s b c : Symbol) :
    val x y z (expression s b c) = Sides.slack (s.point x y z) (b.point x y z) (c.point x y z) := by
  simp only [expression, sub_val, add_val, neg_val, divBy_val _ _ _ _ (by decide : 0 < 2^49),
    divBy_val _ _ _ _ (by decide : 0 < 20), lit_val, pair_val, bonus_val, term_val,
    Nat.cast_pow, Nat.cast_ofNat, ← neg_div]
  rfl

theorem slack_val (a b c : Band) :
    val x y z (slack a b c) = Sides.slack (a.chart x) (b.chart y) (c.chart z) := by
  rw [slack, expression_val]
  simp [point, var_val]

end Symbol
end T22.Rank
