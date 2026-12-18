import T22.TwoProgram
import T22.ForceLanes

/-! The six physical angular forms use independent signed Kronecker checks.
The first two axes are the side products and the third is the anchor product. -/
namespace T22.Two.Program
open ForcePlain
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein

noncomputable def rawSin (w : Witness) := sinR w (R.onevar 2) (R.onevar 0) (R.onevar 1)

theorem rawCheck {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

theorem fromSin {w : Witness} {p : Params} {s d : ℕ} (hd : 0 < d)
    (h : (rawSin w).agreesR p s d = true) (x y z : ℝ) :
    sine w z x y = pEval p s x y z / (d:ℝ) := by
  rw [← R.agreesR_sound hd h, rawSin,sinR_eq,R.val_var,R.val_var,R.val_var]
  rfl

end T22.Two.Program
