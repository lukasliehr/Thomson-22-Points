import T22.PregraphFitRest
import T22.PregraphTable

/-! Exact identity tests against the frozen graph model. -/
noncomputable section
namespace T22.Pregraph.Fit
open T22.ForceCross (R)
open T22.Pregraph.Data.Code (price)

def exactFee (i : Fin 9) :=
  let u := R.onevar 0
  ForcePlain.zeroR (price rowPregraph (point i u) - ForcePlain.polyR (lower i) u - (feeRest i).code u)
def exactInv (i : Fin 9) :=
  let u := R.onevar 0
  ForcePlain.zeroR (Pregraph.poly (rowPregraph.inv (key i)).num (atR i u) -
    ForcePlain.polyR (inv i) u - (invRest i).code u)

end T22.Pregraph.Fit
