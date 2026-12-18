import T22.FaceCrown22_0
import T22.FaceCrown22_96
import T22.FaceCrown22_256
import T22.FaceCrown22_416
import T22.SplitBlend
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
open T22.Split.Joint T22.Split
theorem crownAll22 : Rejected crown22 0 573 :=
  (Rejected.join (Rejected.join crownEnd0 crownEnd96) (Rejected.join crownEnd256 crownEnd416))

end T22.Split.Layers

#print axioms T22.Split.Layers.crownAll22
