import T22.PregraphInsertFitRest
import T22.PregraphInsertTable

/-! Exact identity tests against the frozen graph model. -/
noncomputable section
namespace T22.Pregraph.Insert.Fit
open T22.ForceCross (R)
open T22.Pregraph.Data.Code (price)

def exactFee (i : Fin 9) :=
  let u := R.onevar 0
  ForcePlain.zeroR (price rowInsert (point i u) - ForcePlain.polyR (lower i) u - (feeRest i).code u)
def exactInv (i : Fin 9) :=
  let u := R.onevar 0
  ForcePlain.zeroR (Pregraph.poly (rowInsert.inv (key i)).num (atR i u) -
    ForcePlain.polyR (inv i) u - (invRest i).code u)

end T22.Pregraph.Insert.Fit
