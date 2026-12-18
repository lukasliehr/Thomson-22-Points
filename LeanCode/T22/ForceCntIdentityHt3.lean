import T22.ForceCntCode
import T22.ForceCntTableHt
import T22.ForceCntBernHt3

namespace T22.ForceCnt
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyHt3 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastHt3
open T22.ForceBern.CntHt3
local notation "box" => T22.ForceBern.CntHt3.box
local notation "scale" => T22.ForceBern.CntHt3.scale
local notation "slack" => T22.ForceBern.CntHt3.slack

noncomputable def a := Data.Code.triple rowHt true true
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 (box).V && dataOk box slack && degOK (Nat.succ (box).n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastHt3

theorem identityHt3 : (Data.Code.triple rowHt true true).agreesR ForceBern.CntHt3.box
    ForceBern.CntHt3.slack ForceBern.CntHt3.scale = true :=
  certifyHt3 (a := FastHt3.a) (p := ForceBern.CntHt3.box) (d := ForceBern.CntHt3.scale)
    (s := ForceBern.CntHt3.slack) FastHt3.sizes FastHt3.value

end T22.ForceCnt
