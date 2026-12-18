import T22.PoolWindow0_0
import T22.PoolWindow0_12
import T22.PoolWindow0_45
import T22.PoolWindow0_81
import T22.PoolWindow0_101
import T22.PoolWindow0_128
import T22.PoolWindow0_164
import T22.PoolWindow1_0
import T22.PoolWindow1_13
import T22.PoolWindow1_25
import T22.PoolWindow1_61
import T22.PoolWindow1_97
import T22.PoolWindow1_113
import T22.PoolWindow1_149
import T22.PoolWindow1_185
import T22.PoolWindow2_0
import T22.PoolWindow2_14
import T22.PoolWindow2_50
import T22.PoolWindow2_86
import T22.PoolWindow2_106
import T22.PoolWindow2_142
import T22.PoolWindow2_178
import T22.PoolWindow3_0
import T22.PoolWindow3_12
import T22.PoolWindow3_47
import T22.PoolWindow3_76
import T22.PoolWindow3_100
import T22.PoolWindow3_109
import T22.PoolWindow3_145
import T22.PoolWindow3_181
import T22.PoolWindow4_0
import T22.PoolWindow4_13
import T22.PoolWindow4_49
import T22.PoolWindow4_75
import T22.PoolWindow4_100
import T22.PoolWindow4_111
import T22.PoolWindow4_147
import T22.PoolWindow4_183
import T22.PoolWindow5_0
import T22.PoolWindow5_22
import T22.PoolWindow5_55
import T22.PoolWindow5_75
import T22.PoolWindow5_100
import T22.PoolWindow5_118
import T22.PoolWindow5_154
import T22.PoolWindow5_190
import T22.PoolWindow6_0
import T22.PoolWindow6_15
import T22.PoolWindow6_46
import T22.PoolWindow6_74
import T22.PoolWindow6_103
import T22.PoolWindow6_128
import T22.PoolWindow6_164
import T22.PoolWindow7_0
import T22.PoolWindow7_14
import T22.PoolWindow7_47
import T22.PoolWindow7_80
import T22.PoolWindow7_101
import T22.PoolWindow7_125
import T22.PoolWindow7_161

namespace T22.Census.Sweep
set_option maxRecDepth 16000
theorem verified : ∀ s ∈ pools, Interval s 0 ((s.size+1023)/1024) := by
  intro s hs
  simp only [pools, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window0_0 window0_12) window0_45) window0_81) window0_101) window0_128) window0_164)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window1_0 window1_13) window1_25) window1_61) window1_97) window1_113) window1_149) window1_185)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window2_0 window2_14) window2_50) window2_86) window2_106) window2_142) window2_178)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window3_0 window3_12) window3_47) window3_76) window3_100) window3_109) window3_145) window3_181)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window4_0 window4_13) window4_49) window4_75) window4_100) window4_111) window4_147) window4_183)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window5_0 window5_22) window5_55) window5_75) window5_100) window5_118) window5_154) window5_190)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window6_0 window6_15) window6_46) window6_74) window6_103) window6_128) window6_164)
  · exact (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join (Interval.join window7_0 window7_14) window7_47) window7_80) window7_101) window7_125) window7_161)

theorem first {Y : Config} {q : ℕ} (v : State Y q)
    (e : Price.MeshGate.Eligible 3 q) (r : afterScalar q) : residual.has q :=
  compact verified v e r
#print axioms first
end T22.Census.Sweep
