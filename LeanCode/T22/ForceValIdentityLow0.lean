import T22.ForceValCode
import T22.ForceValBernLow0

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyLow0 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastLow0
open T22.ForceBern.ValLow0
local notation "box" => T22.ForceBern.ValLow0.box
local notation "scale" => T22.ForceBern.ValLow0.scale
local notation "slack" => T22.ForceBern.ValLow0.slack

noncomputable def a := Data.Code.triple low 2 0 0 (low.spans 2) false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastLow0

theorem identityLow0 : (Data.Code.triple low 2 0 0 (low.spans 2) false).agreesR ForceBern.ValLow0.box
    ForceBern.ValLow0.slack ForceBern.ValLow0.scale = true :=
  certifyLow0 (a := FastLow0.a) (p := ForceBern.ValLow0.box) (d := ForceBern.ValLow0.scale)
    (s := ForceBern.ValLow0.slack) FastLow0.sizes FastLow0.value

end T22.ForceVal
