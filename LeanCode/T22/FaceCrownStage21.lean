import T22.FaceCrown21_0
import T22.FaceCrown21_180
import T22.FaceCrown21_540
import T22.FaceCrown21_900
import T22.FaceCrown21_1260
import T22.FaceCrown21_1620
import T22.FaceCrown21_1980
import T22.FaceCrown21_2340
import T22.FaceCrown21_2700
import T22.FaceCrown21_3060
import T22.FaceCrown21_3420
import T22.FaceCrown21_3780
import T22.FaceCrown21_4140
import T22.FaceCrown21_4500
import T22.FaceCrown21_4860
import T22.FaceCrown21_5220
import T22.FaceCrown21_5580
import T22.FaceCrown21_5940
import T22.FaceCrown21_6300
import T22.FaceCrown21_6660
import T22.SplitBlend
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
open T22.Split.Joint T22.Split
theorem crownAll21 : Mixed crown21 crown22 21 0 6667 :=
  (Mixed.join (Mixed.join (Mixed.join (Mixed.join crownPart21_0 crownPart21_180) (Mixed.join crownPart21_540 (Mixed.join crownPart21_900 crownPart21_1260))) (Mixed.join (Mixed.join crownPart21_1620 crownPart21_1980) (Mixed.join crownPart21_2340 (Mixed.join crownPart21_2700 crownPart21_3060)))) (Mixed.join (Mixed.join (Mixed.join crownPart21_3420 crownPart21_3780) (Mixed.join crownPart21_4140 (Mixed.join crownPart21_4500 crownPart21_4860))) (Mixed.join (Mixed.join crownPart21_5220 crownPart21_5580) (Mixed.join crownPart21_5940 (Mixed.join crownPart21_6300 crownPart21_6660)))))

end T22.Split.Layers

#print axioms T22.Split.Layers.crownAll21
