import T22.SplitPriority
import T22.SplitTier15_0008
import T22.SplitTier15_0009
import T22.SplitTier15_0010
import T22.SplitTier15_0011
import T22.SplitTier15_0012
import T22.SplitTier15_0013
import T22.SplitTier15_0014
import T22.SplitTier15_0015
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
theorem flat16_link : Flat.Shared 15 table15.list flat16 :=
  (Flat.Shared.join (Flat.Shared.join (Flat.Shared.join step15_8 step15_9) (Flat.Shared.join step15_10 step15_11)) (Flat.Shared.join (Flat.Shared.join step15_12 step15_13) (Flat.Shared.join step15_14 step15_15)))
theorem priority16 : PrefCovers 16 flat16.list := Flat.cover (n:=15) (by decide) priority15 flat16_link
theorem priority_count16 : flat16.list.length = 30926 := by simp [Flat.list,flat16]

end T22.Split.Layers
#print axioms T22.Split.Layers.priority16
