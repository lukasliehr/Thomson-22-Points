import T22.ForceCntCode
import T22.ForceCntTableEdges
import T22.ForceCntBernEdges0

namespace T22.ForceCnt
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certifyEdges0 {a : R} {p : Params} {d s : ℕ}
    (h₁ : (Nat.ble 1 p.V && dataOk p s && degOK (Nat.succ p.n)
      (Expr.lit (stretch a.den d) * a.num) &&
      bitsOK p (stretch d a.den) (Expr.lit (stretch a.den d) * a.num)) = true)
    (h₂ : signedOK p s (stretch d a.den) (Expr.lit (stretch a.den d) * a.num) = true) :
    a.agreesR p s d = true :=
  R.signedR_sound (show signedCheck p s (stretch d a.den)
    (Expr.lit (stretch a.den d) * a.num) = true from Bool.and_eq_true_iff.mpr ⟨h₁,h₂⟩)

namespace FastEdges0
open T22.ForceBern.CntEdges0
local notation "box" => T22.ForceBern.CntEdges0.box
local notation "scale" => T22.ForceBern.CntEdges0.scale
local notation "slack" => T22.ForceBern.CntEdges0.slack

noncomputable def a := Data.Code.triple rowEdges false false
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num
theorem sizes :
    (Nat.ble 1 (box).V && dataOk box slack && degOK (Nat.succ (box).n) e &&
      bitsOK box c e) = true := by decide +kernel

theorem value : signedOK box slack c e = true := by decide +kernel

end FastEdges0

theorem identityEdges0 : (Data.Code.triple rowEdges false false).agreesR ForceBern.CntEdges0.box
    ForceBern.CntEdges0.slack ForceBern.CntEdges0.scale = true :=
  certifyEdges0 (a := FastEdges0.a) (p := ForceBern.CntEdges0.box) (d := ForceBern.CntEdges0.scale)
    (s := ForceBern.CntEdges0.slack) FastEdges0.sizes FastEdges0.value

end T22.ForceCnt
