import T22.RankGrid
import Mathlib.Tactic.Linarith

/-! Scalar table input and the independent interpolation check.
Both endpoints are exact. The first coordinate in each row is always
the Chebyshev argument over the original (unrestricted) edge/nonedge interval. -/
noncomputable section
namespace T22.Rank.Scalar
open Finset CAP.Enum Thomson22.Scalar

structure Kind where
  e : ℕ
  i : ℕ
  j : ℕ
  c : ℕ

namespace Kind

def key (v : Kind) : ℕ := 1024*v.e + 128*v.i + 16*v.j + v.c

def valid (v : Kind) : Prop :=
  v.i ≤ v.j ∧ v.j ≤ 6 ∧ ((v.e = 0 ∧ v.c ≤ v.i + 4) ∨ (v.e = 1 ∧ v.c = 2))

def rise (c : ℕ) := 10^6 * (205+795*c)

def cutoff (c : ℕ) : ℕ := if c = 0 then 115 else if c = 1 then 435 else 475

def interval (v : Kind) : Grid :=
  if v.e = 0 then
    let d := rise v.c
    let l := (2*334978^2 : ℤ) * v.c - 1000 * d
    ⟨l, (cutoff v.c : ℤ)*d-l, 1000*d⟩
  else if v.i = 0 then ⟨475000,320000,1000000⟩ else ⟨334978,460022,1000000⟩

def shift (e : ℕ) : ℤ := if e = 0 then -525000 else 1129978
def width (e : ℕ) : ℕ := if e = 0 then 1475000 else 460022

def arg (e : ℕ) (t : ℝ) := (2000000*t-shift e)/width e

def normalized (v : Kind) : Grid :=
  let b := v.interval
  ⟨2000000*b.start-shift v.e * b.den, 2000000*b.step, width v.e * b.den⟩

theorem normalized_eq (v : Kind) (x : ℝ) :
    v.normalized.point x = arg v.e (v.interval.point x) :=
  have h : 0 < (v.interval.den:ℝ) := by
    simp only [interval, rise]; split_ifs <;> simp only <;> positivity
  have h' : 0 < (width v.e : ℝ) := by unfold width; split <;> norm_num
  by
    simp only [normalized, Grid.point, arg, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul]
    field_simp
    ring

def contains (v : Kind) (t : ℝ) :=
  (v.interval.start : ℝ) ≤ t * v.interval.den ∧
   t * v.interval.den ≤ v.interval.start + v.interval.step

theorem exists_arg {v : Kind} {t : ℝ} (ha : 0 < v.interval.den)
    (hs : 0 < v.interval.step) (hc : v.contains t) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ v.interval.point x = t :=
  let a := v.interval
  have hden : 0 < (a.den:ℝ) := Nat.cast_pos.mpr ha
  have hstep : 0 < (a.step:ℝ) := Int.cast_pos.mpr hs
  ⟨(t*a.den-a.start) / a.step,
     div_nonneg (sub_nonneg.mpr hc.1) hstep.le,
     (div_le_iff₀ hstep).mpr (by linarith only [show t*a.den ≤ a.start + a.step from hc.2]),
     (div_eq_iff hden.ne').mpr (by rw [mul_div_cancel₀ _ hstep.ne', add_sub_cancel])⟩

end Kind

/-- T₀ through T₉ in the monomial basis. -/
def power (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => v 0 - v 2 + v 4 - v 6 + v 8
  | 1 => v 1 - 3*v 3 + 5*v 5 - 7*v 7 + 9*v 9
  | 2 => 2*v 2 - 8*v 4 + 18*v 6 - 32*v 8
  | 3 => 4*v 3 - 20*v 5 + 56*v 7 - 120*v 9
  | 4 => 8*v 4 - 48*v 6 + 160*v 8
  | 5 => 16*v 5 - 112*v 7 + 432*v 9
  | 6 => 32*v 6 - 256*v 8
  | 7 => 64*v 7 - 576*v 9
  | 8 => 128*v 8
  | 9 => 256*v 9
  | _ => 0

/-- 8P₁ through 8P₅ in the monomial basis, indexed by 0 through 4. -/
def legPower (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => -4*v 1 + 3*v 3
  | 1 => 8*v 0 - 12*v 2 + 15*v 4
  | 2 => 12*v 1 - 30*v 3
  | 3 => 20*v 2 - 70*v 4
  | 4 => 35*v 3
  | 5 => 63*v 4
  | _ => 0

def digit (n width k : ℕ) : ℤ :=
  Int.ofNat (Nat.land (Nat.shiftRight n (Nat.mul width k))
    (Nat.sub (Nat.shiftLeft 1 width) 1)) - Int.ofNat (Nat.shiftLeft 1 (Nat.sub width 1))

structure Input where
  shares : ℕ
  corrections : ℕ
  norm : ℕ
  zonals : ℕ

def loss : ℕ → ℤ
  | 0 => 4544228353466
  | 1 => 7544520306591
  | 2 => 6719429915966
  | 3 => 5245489369091
  | _ => 0

namespace Input

def share (s : Input) (e r k : ℕ) : ℤ := digit s.shares 64 (30*e+10*r+k)
def corr (s : Input) (e i k : ℕ) : ℤ :=
  if e = 0 then digit s.corrections 96 (16*i+k)
  else if k < 6 then digit s.corrections 96 (16*i+10+k) else 0
def diag (s : Input) (i : ℕ) := digit s.norm 80 i
def y (s : Input) (i k : ℕ) := digit s.zonals 48 (5*i+k)

def adjust (s : Input) (e r k : ℕ) : ℤ :=
  s.share e r k * (2^32*21*10^7) + if k = 0 then loss (e+r) * (2^42*7) else 0

def chebCoeff (s : Input) (v : Kind) (k : ℕ) : ℤ :=
  let e : ℤ := v.e
  let d := (v.i:ℤ) + v.j
  let c : ℤ := v.c;
  -((12-d+2*e+c)*s.adjust v.e 0 k + (8+d-2*e-2*c)*s.adjust v.e 1 k +
    c*s.adjust v.e 2 k) - (2*21*10^7)*(s.corr v.e v.i k + s.corr v.e v.j k)
      - (if k = 0 then (2^17*10^7)*(s.diag v.i+s.diag v.j) else 0)

def legCoeff (s : Input) (v : Kind) (k : ℕ) : ℤ :=
  -(2^18*21*10^7)*s.y v.i k*s.y v.j k

def polynomial (s : Input) (v : Kind) : PolynomialPair :=
  ⟨power (s.chebCoeff v), legPower (s.legCoeff v)⟩

def price (s : Input) (v : Kind) (t : ℝ) := (s.polynomial v).value (Kind.arg v.e t) t

/-- Checked ten-node interpolation, without rational reductions. -/
def test (s : Input) (v : Kind) (g : ℕ) (l : List ℤ) : Bool :=
  decide (0 < v.interval.den) && (decide (0 < v.interval.step) &&
  (decide (0 < v.normalized.den) && (s.polynomial v).agrees v.normalized v.interval g l))

def floor (s : Input) (v : Kind) (q : ℤ) : Prop :=
  ∀ t : ℝ, v.contains t → (q:ℝ) ≤ 1000000 * s.price v t

theorem test_sound {s : Input} {v : Kind} {q : ℤ} {g : ℕ} {l : List ℤ} {tree : Cuts}
    (h : s.test v g l = true) (hc : check q g l tree = true) : s.floor v q :=
  have hh : 0 < v.interval.den ∧ 0 < v.interval.step ∧ 0 < v.normalized.den ∧
     (s.polynomial v).agrees v.normalized v.interval g l = true := by
    simpa only [test, Bool.and_eq_true, decide_eq_true_eq] using h
  fun t ht =>
    let ⟨x,hx,hx',e⟩ := Kind.exists_arg hh.1 hh.2.1 ht
    by simpa only [v.normalized_eq, e, price] using!
      PolynomialPair.sound hh.2.2.1 hh.1 hh.2.2.2 hc hx hx'

end Input
end T22.Rank.Scalar
