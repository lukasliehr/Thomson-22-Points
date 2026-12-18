import T22.ForceValCode
import T22.ForceValBernSeven0a

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifySeven0a {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastSeven0a
open T22.ForceBern.ValSeven0a
local notation "box" => T22.ForceBern.ValSeven0a.box
local notation "scale" => T22.ForceBern.ValSeven0a.scale
local notation "slack" => T22.ForceBern.ValSeven0a.slack

noncomputable def a := Data.Code.triple seven 2 0 0 ⟨-1000,475⟩ false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastSeven0a

theorem identitySeven0a : (Data.Code.triple seven 2 0 0 ⟨-1000,475⟩ false).agreesR ForceBern.ValSeven0a.box
    ForceBern.ValSeven0a.slack ForceBern.ValSeven0a.scale = true :=
  certifySeven0a (a := FastSeven0a.a) (p := ForceBern.ValSeven0a.box) (d := ForceBern.ValSeven0a.scale)
    (s := ForceBern.ValSeven0a.slack) FastSeven0a.sizes FastSeven0a.value

end T22.ForceVal
