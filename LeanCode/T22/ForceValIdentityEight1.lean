import T22.ParamSevenData
import T22.ForceValCode
import T22.ForceValBernEight1

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyEight1 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastEight1
open T22.ForceBern.ValEight1
local notation "box" => T22.ForceBern.ValEight1.box
local notation "scale" => T22.ForceBern.ValEight1.scale
local notation "slack" => T22.ForceBern.ValEight1.slack

noncomputable def a := Data.Code.triple T22.Seven.eight 2 0 1 (T22.Seven.eight.spans 2) false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastEight1

theorem identityEight1 : (Data.Code.triple T22.Seven.eight 2 0 1 (T22.Seven.eight.spans 2) false).agreesR ForceBern.ValEight1.box
    ForceBern.ValEight1.slack ForceBern.ValEight1.scale = true :=
  certifyEight1 (a := FastEight1.a) (p := ForceBern.ValEight1.box) (d := ForceBern.ValEight1.scale)
    (s := ForceBern.ValEight1.slack) FastEight1.sizes FastEight1.value

end T22.ForceVal
