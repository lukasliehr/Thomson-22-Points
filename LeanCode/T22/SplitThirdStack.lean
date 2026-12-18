import T22.SplitSparse
import T22.SplitStarPlan
import T22.SplitThird18_0
import T22.SplitThird18_64
import T22.SplitThird18_544
import T22.SplitThird19_0
import T22.SplitThird19_480
import T22.SplitThird19_960
import T22.SplitThird19_1440
import T22.SplitThird19_1920
import T22.SplitThird19_2400
import T22.SplitThird20_0
import T22.SplitThird20_480
import T22.SplitThird20_960
import T22.SplitThird20_1440
import T22.SplitThird20_1920
import T22.SplitThird20_2400
import T22.SplitThird20_2880
import T22.SplitThird20_3360
import T22.SplitThird20_3840
import T22.SplitThird21_0
import T22.SplitThird21_480
import T22.SplitThird21_960
import T22.SplitThird21_1440
import T22.SplitThird21_1920
import T22.SplitThird21_2400
import T22.SplitThird21_2880
import T22.SplitThird21_3360
import T22.SplitThird21_3840
import T22.SplitThird21_4320
import T22.SplitThird21_4800
import T22.SplitTally0
import T22.SplitTally64
import T22.SplitTally864
import T22.SplitTally1664
import T22.SplitTally2464
import T22.SplitTally3264
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
open T22.Split.Orbits
theorem allThird18 : T22.Split.Stars.Cases dense18 third19 18 1024 2048 :=
  (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird18_0) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird18_64) (T22.Split.Stars.Cases.rings partThird18_544)))
theorem allThird19 : T22.Split.Stars.Cases third19 third20 19 0 2403 :=
  (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird19_0) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird19_480) (T22.Split.Stars.Cases.rings partThird19_960))) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird19_1440) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird19_1920) (T22.Split.Stars.Cases.rings partThird19_2400))))
theorem allThird20 : T22.Split.Stars.Cases third20 third21 20 0 4300 :=
  (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird20_0) (T22.Split.Stars.Cases.rings partThird20_480)) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird20_960) (T22.Split.Stars.Cases.rings partThird20_1440))) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird20_1920) (T22.Split.Stars.Cases.rings partThird20_2400)) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.rings partThird20_2880) (T22.Split.Stars.Cases.join partThird20_3360 partThird20_3840))))
theorem allThird21 : T22.Split.Stars.Cases third21 third22 21 0 5098 :=
  (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join partThird21_0 partThird21_480) (T22.Split.Stars.Cases.join partThird21_960 (T22.Split.Stars.Cases.join partThird21_1440 partThird21_1920))) (T22.Split.Stars.Cases.join (T22.Split.Stars.Cases.join partThird21_2400 (T22.Split.Stars.Cases.join partThird21_2880 partThird21_3360)) (T22.Split.Stars.Cases.join partThird21_3840 (T22.Split.Stars.Cases.join partThird21_4320 partThird21_4800))))

end T22.Split.Layers

noncomputable section
namespace T22.Split
open Layers
theorem allThird22 : Rejected third22 0 3341 :=
  (Rejected.join (Rejected.join rejectThirdPage0 (Rejected.join rejectThirdPage64 rejectThirdPage864)) (Rejected.join rejectThirdPage1664 (Rejected.join rejectThirdPage2464 rejectThirdPage3264)))

theorem closed_two : Stars.Visits 18 (takeRows flat18 2048).list :=
  have h : Stars.Visits 22 third22.list := Stars.Visits.prior allThird22.finish
  have d : Stars.Visits 21 third21.list := Stars.Cases.next allThird21 (by decide) h
  have c : Stars.Visits 20 third20.list := Stars.Cases.next allThird20 (by decide) d
  have b : Stars.Visits 19 third19.list := Stars.Cases.next allThird19 (by decide) c
  have s : Stars.Cases flat18 third19 18 1024 2048 :=
    by simpa only [dense18_eq] using allThird18
  fun g hg =>
    let ⟨k,hk,e⟩ := List.mem_map.mp hg
    if u : k < 1024 then Stars.Visits.prior closed_thousand.prune _ (List.mem_map.mpr ⟨k,List.mem_range.mpr u,e⟩)
    else e ▸ fun lim => Stars.Plan.go (by decide) _
      (s k (le_of_not_gt u) (List.mem_range.mp hk) lim) b

end T22.Split
#print axioms T22.Split.closed_two
