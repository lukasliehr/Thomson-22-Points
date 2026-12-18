import T22.ForceCrossProofSSD
import T22.ForceCrossProofSXX
import T22.ForceCrossProofDXX
import T22.ForceCrossProofXXY
import T22.ForceCrossProofYYY
import T22.ForceCrossLocal
import T22.ForceCap

namespace T22.ForceCross

theorem crossing : ExcludeMarked :=
  excluded fun
    | .SSD => checkedSSD
    | .SXX => checkedSXX
    | .DXX => checkedDXX
    | .XXY => checkedXXY
    | .YYY => checkedYYY

end T22.ForceCross
namespace T22.Force

theorem crossing {Y : Config} (hy : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) : Drawing.NoCross Y 0.470 :=
  ForceCross.not_crossing ForceCross.crossing hy hs (cap hy hs hu) hu

end T22.Force
#print axioms T22.Force.crossing
