import T22.RankExpansion

/-! Variable vertex corrections. The counts of incident edges in a triple
still use the original mesh degrees. The labels a and b are free choices
of rows in the correction arrays. -/
noncomputable section
namespace T22.Site
open Finset Rank Rank.Scalar CAP.Wsos

variable (s : Input)

def shifted (v : Kind) (a b k : ℕ) : ℤ :=
  let e : ℤ := v.e
  let d := (v.i:ℤ) + v.j
  let c : ℤ := v.c;
  -((12-d+2*e+c)*fixed.adjust v.e 0 k + (8+d-2*e-2*c)*fixed.adjust v.e 1 k +
    c*fixed.adjust v.e 2 k) - (2*21*10^7)*(s.corr v.e a k + s.corr v.e b k)
      - (if k = 0 then (2^17*10^7)*(s.diag a+s.diag b) else 0)

def harmonics (a b k : ℕ) : ℤ :=
  -(2^18*21*10^7)*s.y a k*s.y b k

def poly (v : Kind) (a b : ℕ) : PolynomialPair :=
  ⟨power (shifted s v a b), legPower (harmonics s a b)⟩

def core (v : Kind) (a b : ℕ) (x : ℝ) :=
  fixed.original v x - 2*(s.corrValue v.e a x + s.corrValue v.e b x)
    - (s.diagValue a + s.diagValue b)/21

def price (v : Kind) (a b : ℕ) (t : ℝ) :=
  (poly s v a b).value (Kind.arg v.e t) t

def Bound (v : Kind) (a b : ℕ) (q : ℤ) : Prop :=
  ∀ t : ℝ, v.contains t → (q:ℝ) ≤ 1000000 * price s v a b t

def check (v : Kind) (a b g : ℕ) (l : List ℤ) (q : ℤ) (t : Thomson22.Scalar.Cuts) :=
  decide (0 < v.interval.den) && (decide (0 < v.interval.step) &&
  (decide (0 < v.normalized.den) && ((poly s v a b).agrees v.normalized v.interval g l &&
    Thomson22.Scalar.check q g l t)))

theorem sound {s : Input} {v : Kind} {a b g : ℕ} {l : List ℤ} {q : ℤ}
    {t : Thomson22.Scalar.Cuts} (h : check s v a b g l q t = true) : Bound s v a b q :=
  have hh : 0 < v.interval.den ∧ 0 < v.interval.step ∧ 0 < v.normalized.den ∧
     (poly s v a b).agrees v.normalized v.interval g l = true ∧
     Thomson22.Scalar.check q g l t = true := by
    simpa only [check, Bool.and_eq_true, decide_eq_true_eq] using h
  fun t ht =>
    let ⟨x,hx,hx',e⟩ := Kind.exists_arg hh.1 hh.2.1 ht
    by simpa only [v.normalized_eq, e, price] using!
      PolynomialPair.sound hh.2.2.1 hh.1 hh.2.2.2.1 hh.2.2.2.2 hx hx'

end T22.Site
