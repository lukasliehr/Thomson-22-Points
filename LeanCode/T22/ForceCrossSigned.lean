import T22.ForceCrossCircuit

/-! Use one signed Kronecker evaluation for the large trivariate identities.
The small coefficient budget still uses the pair of natural evaluations. -/
namespace T22.Force.Poly
open CAP CAP.Bernstein

def signed (v : Fin 3 → ℕ) : Expr → ℤ
  | .var i => v i
  | .lit k => k
  | .neg a => -signed v a
  | .plus a b => signed v a + signed v b
  | .times a b => signed v a * signed v b

theorem signed_val (v : Fin 3 → ℕ) (e : Expr) :
    signed v e = (e.unsigned v).1 - ((e.unsigned v).2:ℤ) := by
  induction e <;> simp [signed, Expr.unsigned, *] <;> ring

def signedOK (P : Params) (data c : ℕ) (e : Expr) : Bool :=
  decide (signed (kpt P.V (Nat.succ P.n)) e + (Nat.mul c (bias P):ℤ) = (Nat.mul c data:ℤ))

theorem signedOK_sound {P : Params} {d c : ℕ} {e : Expr}
    (h : signedOK P d c e = true) : wordOK P d c e = true :=
  let v := kpt P.V (Nat.succ P.n)
  have hv : signed v e + (Nat.mul c (bias P):ℤ) = (Nat.mul c d:ℤ) := of_decide_eq_true h
  have he : (e.unsigned v).1 + c * bias P = (e.unsigned v).2 + c * d := by
    rw [signed_val] at hv
    change ((e.unsigned v).1:ℤ) - (e.unsigned v).2 + ((c * bias P:ℕ):ℤ) = ((c*d:ℕ):ℤ) at hv
    omega
  by change Nat.beq ((e.unsigned v).1 + c * bias P) ((e.unsigned v).2 + c * d) = true; rw [he]; exact Nat.beq_refl _

def signedCheck (P : Params) (data c : ℕ) (e : Expr) : Bool :=
  Nat.ble 1 P.V && dataOk P data && degOK (Nat.succ P.n) e &&
    bitsOK P c e && signedOK P data c e

theorem signedCheck_sound {P : Params} {d c : ℕ} {e : Expr}
    (h : signedCheck P d c e = true) : check P d c e = true :=
  let h' := Bool.and_eq_true_iff.mp h
  Bool.and_eq_true_iff.mpr ⟨h'.1,signedOK_sound h'.2⟩

end T22.Force.Poly
namespace T22.ForceCross.R
open T22.Force.Poly CAP.Bernstein

def signedR (a : R) (P : Params) (data d : ℕ) : Bool :=
  signedCheck P data (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)

theorem signedR_sound {a : R} {P : Params} {data d : ℕ}
    (h : a.signedR P data d = true) : a.agreesR P data d = true :=
  signedCheck_sound h

end T22.ForceCross.R
