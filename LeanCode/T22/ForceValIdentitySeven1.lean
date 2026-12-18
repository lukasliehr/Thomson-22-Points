import T22.ForceValCode
import T22.ForceValBernSeven1

namespace T22.ForceVal
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifySeven1 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastSeven1
open T22.ForceBern.ValSeven1
local notation "box" => T22.ForceBern.ValSeven1.box
local notation "scale" => T22.ForceBern.ValSeven1.scale
local notation "slack" => T22.ForceBern.ValSeven1.slack

noncomputable def a := Data.Code.triple seven 2 0 1 (seven.spans 2) false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastSeven1

theorem identitySeven1 : (Data.Code.triple seven 2 0 1 (seven.spans 2) false).agreesR ForceBern.ValSeven1.box
    ForceBern.ValSeven1.slack ForceBern.ValSeven1.scale = true :=
  certifySeven1 (a := FastSeven1.a) (p := ForceBern.ValSeven1.box) (d := ForceBern.ValSeven1.scale)
    (s := ForceBern.ValSeven1.slack) FastSeven1.sizes FastSeven1.value

end T22.ForceVal
