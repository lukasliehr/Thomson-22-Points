import T22.ParamPoleSizeOutside
import T22.ParamPoleSignOutside

namespace T22.Seven.Pole.BankOutside
open ForceCross (R stretch)
open T22.Force.Poly CAP.Bernstein
open T22.ForceBern.PoleOutside
set_option maxRecDepth 40000
set_option maxHeartbeats 0
set_option Elab.async false

theorem value : signedOK box slack c e = true := by decide +kernel

theorem equality : (Code.raw .outside).agreesR box slack scale = true :=
  R.signedR_sound (show signedCheck box slack c e = true from Bool.and_eq_true_iff.mpr ⟨sizes,value⟩)

theorem done : Passed .outside :=
  Code.checked (by decide : 0 < scale) equality sign cone_ok

end T22.Seven.Pole.BankOutside
#print axioms T22.Seven.Pole.BankOutside.done
