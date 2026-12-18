import T22.ForceValCode
import T22.ForceValBernHigh2

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyHigh2 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastHigh2
open T22.ForceBern.ValHigh2
local notation "box" => T22.ForceBern.ValHigh2.box
local notation "scale" => T22.ForceBern.ValHigh2.scale
local notation "slack" => T22.ForceBern.ValHigh2.slack

noncomputable def a := Data.Code.triple high 2 1 1 (high.spans 2) false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastHigh2

theorem identityHigh2 : (Data.Code.triple high 2 1 1 (high.spans 2) false).agreesR ForceBern.ValHigh2.box
    ForceBern.ValHigh2.slack ForceBern.ValHigh2.scale = true :=
  certifyHigh2 (a := FastHigh2.a) (p := ForceBern.ValHigh2.box) (d := ForceBern.ValHigh2.scale)
    (s := ForceBern.ValHigh2.slack) FastHigh2.sizes FastHigh2.value

end T22.ForceVal
