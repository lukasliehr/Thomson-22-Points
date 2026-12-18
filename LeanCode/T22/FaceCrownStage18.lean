import T22.FaceCrown18_0
import T22.FaceCrown18_196
import T22.FaceCrown18_588
import T22.FaceCrown18_980
import T22.FaceCrown18_1372
import T22.FaceCrown18_1764
import T22.FaceCrown18_2156
import T22.FaceCrown18_2548
import T22.FaceCrown18_2940
import T22.FaceCrown18_3332
import T22.FaceCrown18_3724
import T22.FaceCrown18_4116
import T22.FaceCrown18_4508
import T22.FaceCrown18_4900
import T22.FaceCrown18_5292
import T22.SplitBlend
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
open T22.Split.Joint T22.Split
theorem crownAll18 : Mixed crown18 crown19 18 0 5516 :=
  (Mixed.join (Mixed.join (Mixed.join crownPart18_0 (Mixed.join crownPart18_196 crownPart18_588)) (Mixed.join (Mixed.join crownPart18_980 crownPart18_1372) (Mixed.join crownPart18_1764 crownPart18_2156))) (Mixed.join (Mixed.join (Mixed.join crownPart18_2548 crownPart18_2940) (Mixed.join crownPart18_3332 crownPart18_3724)) (Mixed.join (Mixed.join crownPart18_4116 crownPart18_4508) (Mixed.join crownPart18_4900 crownPart18_5292))))

end T22.Split.Layers

#print axioms T22.Split.Layers.crownAll18
