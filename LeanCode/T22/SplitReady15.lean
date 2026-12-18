import T22.SplitBridge
import T22.SplitRun14_0008
import T22.SplitRun14_0009
import T22.SplitRun14_0010
import T22.SplitRun14_0011
import T22.SplitRun14_0012
import T22.SplitRun14_0013
import T22.SplitRun14_0014
import T22.SplitRun14_0015
noncomputable section
open CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
theorem tier14 : Shared 14 table14.list table15 := 
  (Shared.join (Shared.join (Shared.join done14_8 done14_9) (Shared.join done14_10 done14_11)) (Shared.join (Shared.join done14_12 done14_13) (Shared.join done14_14 done14_15)))
theorem priority15 : PrefCovers 15 table15.list :=
  PrefCovers.families (n := 14) (by decide) coverage14.pref sizes15 layouts15 tier14
theorem priority_count15 : table15.list.length = 6244 := table15.length.trans idxslice15_1.count

end T22.Split.Layers
#print axioms T22.Split.Layers.priority15
