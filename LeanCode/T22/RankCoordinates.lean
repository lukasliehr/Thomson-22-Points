import T22.RankFraction
import T22.RankCharts

/-! Integer identities transport the radial comparison to the coordinates
of the Bernstein arrays, including the two restricted strong-contact axes. -/
noncomputable section
namespace T22.Rank.Fraction
open Symbolic.Poly Sides
variable (x y z : ℝ)

def chart (b : Band) (u : Fraction) :=
  (lit b.lo + lit b.step * u).divBy b.den

def nativeCoord (b : Band) (u : Fraction) :=
  match b with
  | .strong => (lit 70011 + lit 160000*u).divBy 230011
  | _ => u

theorem chart_val (b : Band) (u : Fraction) :
    val x y z (chart b u) = (b.chart (val x y z u)).t := by
  rw [chart, divBy_val _ _ _ _ (by cases b <;> decide : 0 < b.den),
    add_val, mul_val, lit_val, lit_val, Int.cast_natCast]
  rfl

theorem nativeCoord_val (b : Band) (u : Fraction) :
    val x y z (nativeCoord b u) = b.nativeCoord (val x y z u) :=
  match b with
  | .far | .edge => rfl
  | .strong => by
    rw [nativeCoord, divBy_val _ _ _ _ (by decide : 0 < 230011),
      add_val, mul_val, lit_val, lit_val, Nat.cast_ofNat, Int.cast_ofNat, Int.cast_ofNat]
    rfl

def equivTest (p q : Fraction) : Bool :=
  Symbolic.Poly.check ⟨24, 2048, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1⟩ 0 0 (p-q).num

theorem equiv_sound {p q : Fraction} (h : equivTest p q = true) :
    val x y z p = val x y z q :=
  have hv : val x y z (p-q) = 0 := by
    simp only [val, check_sound h x y z, Nat.cast_zero, zero_mul, zero_div]
  sub_eq_zero.mp ((sub_val _ _ _ _ _).symm.trans hv)

def stretchOf (e : Bool) (v : List ℤ) (d : ℕ) :=
  (horner (lit 2 - lit 2 * chart (Band.original e) (var 0)) v).divBy d

def native (a : List ℤ) (u : Fraction) := (horner u a).divBy (2^49)

theorem native_val (a : List ℤ) (u : Fraction) :
    val x y z (native a u) = Radial.eval (val x y z u) a / 2^49 := by
  rw [native, divBy_val _ _ _ _ (by decide : 0 < 2^49), horner_val, Nat.cast_pow, Nat.cast_ofNat]

theorem stretch_eq {b : Band} {v a : List ℤ} {d : ℕ} (hd : 0 < d)
    (h : equivTest (stretchOf b.mesh v d) (native a (var 0)) = true) (r : ℝ) :
    Radial.eval (2 - 2*(b.chart r).t) v / d = Radial.eval (b.nativeCoord r) a / 2^49 :=
  have h1 := equiv_sound (b.nativeCoord r) 0 0 h
  by
    simp only [stretchOf, divBy_val _ _ _ _ hd, native_val, horner_val, sub_val,
      mul_val, chart_val, lit_val, var_val] at h1
    simpa [Band.original_chart] using h1

structure Basis where
  st : List ℤ
  h : List ℤ
  q : List ℤ

def fit (b : Basis) (e : Bool) : Bool :=
  let a := row e
  equivTest (stretchOf e a.s a.d) (native b.st (var 0)) &&
    (equivTest (stretchOf e a.h a.d) (native b.h (var 0)) &&
     equivTest (stretchOf e a.q a.d) (native b.q (var 0)))

theorem denominator_pos (e : Bool) : 0 < (row e).d :=
  let ⟨_,ht⟩ := certified e
  of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1

end T22.Rank.Fraction
