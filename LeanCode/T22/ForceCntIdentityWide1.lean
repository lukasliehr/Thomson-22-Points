import T22.ForceCntCode
import T22.ForceCntTableWide
import T22.ForceCntBernWide1

namespace T22.ForceCnt
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyWide1 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastWide1
open T22.ForceBern.CntWide1
local notation "box" => T22.ForceBern.CntWide1.box
local notation "scale" => T22.ForceBern.CntWide1.scale
local notation "slack" => T22.ForceBern.CntWide1.slack

noncomputable def a := Data.Code.triple rowWide false true
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 (box).V && dataOk box slack && degOK (Nat.succ (box).n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastWide1

theorem identityWide1 : (Data.Code.triple rowWide false true).agreesR ForceBern.CntWide1.box
    ForceBern.CntWide1.slack ForceBern.CntWide1.scale = true :=
  certifyWide1 (a := FastWide1.a) (p := ForceBern.CntWide1.box) (d := ForceBern.CntWide1.scale)
    (s := ForceBern.CntWide1.slack) FastWide1.sizes FastWide1.value

end T22.ForceCnt
