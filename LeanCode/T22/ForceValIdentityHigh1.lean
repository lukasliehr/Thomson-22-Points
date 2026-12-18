import T22.ForceValCode
import T22.ForceValBernHigh1

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyHigh1 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastHigh1
open T22.ForceBern.ValHigh1
local notation "box" => T22.ForceBern.ValHigh1.box
local notation "scale" => T22.ForceBern.ValHigh1.scale
local notation "slack" => T22.ForceBern.ValHigh1.slack

noncomputable def a := Data.Code.triple high 2 0 1 (high.spans 2) false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastHigh1

theorem identityHigh1 : (Data.Code.triple high 2 0 1 (high.spans 2) false).agreesR ForceBern.ValHigh1.box
    ForceBern.ValHigh1.slack ForceBern.ValHigh1.scale = true :=
  certifyHigh1 (a := FastHigh1.a) (p := ForceBern.ValHigh1.box) (d := ForceBern.ValHigh1.scale)
    (s := ForceBern.ValHigh1.slack) FastHigh1.sizes FastHigh1.value

end T22.ForceVal
