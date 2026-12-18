import T22.RankBind

/-! Evaluate the large Kronecker word with one signed integer per
intermediate result. Degree and magnitude still use the unsigned bound.
The result implies the original Lean4CAP comparison. -/
noncomputable section
namespace T22.Rank.Symbolic.Poly
open CAP CAP.Bernstein

def signed (g : Fin 3 → ℕ) : Expr → ℤ
  | .lit k => k
  | .var i => g i
  | .neg a => -(signed g a)
  | .plus a b => signed g a + signed g b
  | .times a b => signed g a * signed g b

theorem signed_eq (g : Fin 3 → ℕ) (e : Expr) :
    signed g e = ((Expr.unsigned g e).1:ℤ) - (Expr.unsigned g e).2 := by
  induction e <;> simp [signed, Expr.unsigned, *] <;> ring

def signedOK (p : Params) (data c : ℕ) (e : Expr) : Bool :=
  signed (kpt p.V (p.n+1)) e == (c:ℤ)*(data - (bias p:ℤ))

theorem signed_sound {p : Params} {data c : ℕ} {e : Expr}
    (h : signedOK p data c e = true) : wordOK p data c e = true :=
  have he := eq_of_beq h
  let q := Expr.unsigned (kpt p.V (p.n+1)) e
  have hz : (q.1 : ℤ) - q.2 = (c:ℤ)*(data - (bias p:ℤ)) :=
    (signed_eq _ _).symm.trans he
  have hw : (q.1 : ℤ) + c * (bias p:ℤ) = (q.2:ℤ) + c * (data:ℤ) := by
    linarith only [hz]
  Nat.beq_eq.mpr (show q.1 + c * bias p = q.2 + c * data by exact_mod_cast hw)

end T22.Rank.Symbolic.Poly
namespace T22.Rank.Fraction
open Symbolic.Poly CAP.Bernstein

def small (f : Fraction) (scale : ℕ) := f.den / Nat.gcd f.den scale
def lift (f : Fraction) (scale : ℕ) := scale / Nat.gcd f.den scale
def cleared (f : Fraction) (scale : ℕ) := Expr.lit (f.lift scale) * f.num

def sane (f : Fraction) (p : Params) (data scale : ℕ) :=
  Nat.ble 1 (f.small scale) && (Nat.ble 1 (f.lift scale) &&
    (Nat.ble 1 p.V && dataOk p data && degOK (p.n+1) (f.cleared scale) &&
      bitsOK p (f.small scale) (f.cleared scale)))

theorem of_signed {p : Params} {data scale : ℕ} {f : Fraction}
    (hs : f.sane p data scale = true)
    (hw : signedOK p data (f.small scale) (f.cleared scale) = true) :
    f.agrees p data scale = true :=
  let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  let ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₂
  Bool.and_eq_true_iff.mpr ⟨h₁, Bool.and_eq_true_iff.mpr ⟨h₃,
    Bool.and_eq_true_iff.mpr ⟨h₄, signed_sound hw⟩⟩⟩

end T22.Rank.Fraction
