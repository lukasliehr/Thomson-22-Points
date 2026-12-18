import T22.ParamPoleCode
import T22.ParamPoleBernRim

namespace T22.Seven.Pole.BankRim
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
open T22.ForceBern.PoleRim
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def a := Code.raw .rim
noncomputable def c := stretch scale a.den
noncomputable def e := Expr.lit (stretch a.den scale) * a.num

theorem sizes :
    (Nat.ble 1 box.V && dataOk box slack && degOK (Nat.succ box.n) e &&
      bitsOK box c e) = true := by decide +kernel

end T22.Seven.Pole.BankRim
