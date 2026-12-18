import T22.FaceCrown20_0
import T22.FaceCrown20_260
import T22.FaceCrown20_1560
import T22.FaceCrown20_2860
import T22.FaceCrown20_4160
import T22.FaceCrown20_5460
import T22.FaceCrown20_6760
import T22.FaceCrown20_8060
import T22.FaceCrown20_9360
import T22.FaceCrown20_10660
import T22.FaceCrown20_11960
import T22.FaceCrown20_13260
import T22.FaceCrown20_14560
import T22.FaceCrown20_15860
import T22.FaceCrown20_17160
import T22.FaceCrown20_18460
import T22.FaceCrown20_19760
import T22.FaceCrown20_21060
import T22.FaceCrown20_22360
import T22.FaceCrown20_23660
import T22.SplitBlend
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
open T22.Split.Joint T22.Split
theorem crownAll20 : Mixed crown20 crown21 20 0 24012 :=
  (Mixed.join (Mixed.join (Mixed.join (Mixed.join crownPart20_0 crownPart20_260) (Mixed.join crownPart20_1560 (Mixed.join crownPart20_2860 crownPart20_4160))) (Mixed.join (Mixed.join crownPart20_5460 crownPart20_6760) (Mixed.join crownPart20_8060 (Mixed.join crownPart20_9360 crownPart20_10660)))) (Mixed.join (Mixed.join (Mixed.join crownPart20_11960 crownPart20_13260) (Mixed.join crownPart20_14560 (Mixed.join crownPart20_15860 crownPart20_17160))) (Mixed.join (Mixed.join crownPart20_18460 crownPart20_19760) (Mixed.join crownPart20_21060 (Mixed.join crownPart20_22360 crownPart20_23660)))))

end T22.Split.Layers

#print axioms T22.Split.Layers.crownAll20
