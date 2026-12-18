import T22.ForceValCode
import T22.ForceValBernSeven0b

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifySeven0b {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastSeven0b
open T22.ForceBern.ValSeven0b
local notation "box" => T22.ForceBern.ValSeven0b.box
local notation "scale" => T22.ForceBern.ValSeven0b.scale
local notation "slack" => T22.ForceBern.ValSeven0b.slack

noncomputable def a := Data.Code.triple seven 2 0 0 ⟨475,795⟩ true
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastSeven0b

theorem identitySeven0b : (Data.Code.triple seven 2 0 0 ⟨475,795⟩ true).agreesR ForceBern.ValSeven0b.box
    ForceBern.ValSeven0b.slack ForceBern.ValSeven0b.scale = true :=
  certifySeven0b (a := FastSeven0b.a) (p := ForceBern.ValSeven0b.box) (d := ForceBern.ValSeven0b.scale)
    (s := ForceBern.ValSeven0b.slack) FastSeven0b.sizes FastSeven0b.value

end T22.ForceVal
