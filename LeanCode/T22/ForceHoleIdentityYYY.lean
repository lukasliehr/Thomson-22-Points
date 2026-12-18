import T22.ForceHoleCode
import T22.ForceHoleBernYYY

namespace T22.ForceHole
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyYYY {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastYYY
open T22.ForceBern.HoleYYY
local notation "box" => T22.ForceBern.HoleYYY.box
local notation "scale" => T22.ForceBern.HoleYYY.scale
local notation "slack" => T22.ForceBern.HoleYYY.slack

noncomputable def a := Code.threeExpr
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastYYY

theorem identityYYY : (Code.threeExpr).agreesR ForceBern.HoleYYY.box
    ForceBern.HoleYYY.slack ForceBern.HoleYYY.scale = true :=
  certifyYYY (a := FastYYY.a) (p := ForceBern.HoleYYY.box) (d := ForceBern.HoleYYY.scale)
    (s := ForceBern.HoleYYY.slack) FastYYY.sizes FastYYY.value

end T22.ForceHole
