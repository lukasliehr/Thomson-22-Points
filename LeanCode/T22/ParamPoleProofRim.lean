import T22.ParamPoleSizeRim
import T22.ParamPoleSignRim

namespace T22.Seven.Pole.BankRim
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
open T22.ForceBern.PoleRim
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem value : signedOK box slack c e = true := by decide +kernel

theorem equality : (Code.raw .rim).agreesR box slack scale = true :=
  R.signedR_sound (show signedCheck box slack c e = true from Bool.and_eq_true_iff.mpr ⟨sizes,value⟩)

theorem done : Passed .rim :=
  Code.checked (by decide : 0 < scale) equality sign cone_ok

end T22.Seven.Pole.BankRim
#print axioms T22.Seven.Pole.BankRim.done
