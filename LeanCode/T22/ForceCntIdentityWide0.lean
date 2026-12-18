import T22.ForceCntCode
import T22.ForceCntTableWide
import T22.ForceCntBernWide0

namespace T22.ForceCnt
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyWide0 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastWide0
open T22.ForceBern.CntWide0
local notation "box" => T22.ForceBern.CntWide0.box
local notation "scale" => T22.ForceBern.CntWide0.scale
local notation "slack" => T22.ForceBern.CntWide0.slack

noncomputable def a := Data.Code.triple rowWide false false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 (box).V && dataOk box slack && degOK (Nat.succ (box).n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastWide0

theorem identityWide0 : (Data.Code.triple rowWide false false).agreesR ForceBern.CntWide0.box
    ForceBern.CntWide0.slack ForceBern.CntWide0.scale = true :=
  certifyWide0 (a := FastWide0.a) (p := ForceBern.CntWide0.box) (d := ForceBern.CntWide0.scale)
    (s := ForceBern.CntWide0.slack) FastWide0.sizes FastWide0.value

end T22.ForceCnt
