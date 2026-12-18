import T22.BillSlice00
import T22.BillSlice01
import T22.BillSlice02
import T22.BillSlice03
import T22.BillSlice04
import T22.BillSlice05
import T22.BillSlice06
import T22.BillSlice07
import T22.BillSlice08
import T22.BillSlice09
import T22.BillSlice10
import T22.BillSlice11
import T22.BillSlice12
import T22.BillSlice13
import T22.BillSlice14
import T22.BillSlice15
import T22.BillSlice16
import T22.BillSlice17
import T22.BillSlice18
import T22.BillSlice19
import T22.BillSlice20
import T22.BillSlice21
import T22.BillSlice22
import T22.BillSlice23

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price0_8192 : segment 0 8192 = true := join_segments (i := 0) (a := 4096) (b := 4096) price0_4096 price4096_8192
theorem price8192_16384 : segment 8192 8192 = true := join_segments (i := 8192) (a := 4096) (b := 4096) price8192_12288 price12288_16384
theorem price16384_24576 : segment 16384 8192 = true := join_segments (i := 16384) (a := 4096) (b := 4096) price16384_20480 price20480_24576
theorem price24576_32768 : segment 24576 8192 = true := join_segments (i := 24576) (a := 4096) (b := 4096) price24576_28672 price28672_32768
theorem price32768_40960 : segment 32768 8192 = true := join_segments (i := 32768) (a := 4096) (b := 4096) price32768_36864 price36864_40960
theorem price40960_49152 : segment 40960 8192 = true := join_segments (i := 40960) (a := 4096) (b := 4096) price40960_45056 price45056_49152
theorem price49152_57344 : segment 49152 8192 = true := join_segments (i := 49152) (a := 4096) (b := 4096) price49152_53248 price53248_57344
theorem price57344_65536 : segment 57344 8192 = true := join_segments (i := 57344) (a := 4096) (b := 4096) price57344_61440 price61440_65536
theorem price65536_73728 : segment 65536 8192 = true := join_segments (i := 65536) (a := 4096) (b := 4096) price65536_69632 price69632_73728
theorem price73728_81920 : segment 73728 8192 = true := join_segments (i := 73728) (a := 4096) (b := 4096) price73728_77824 price77824_81920
theorem price81920_90112 : segment 81920 8192 = true := join_segments (i := 81920) (a := 4096) (b := 4096) price81920_86016 price86016_90112
theorem price90112_98282 : segment 90112 8170 = true := join_segments (i := 90112) (a := 4096) (b := 4074) price90112_94208 price94208_98282
theorem price0_16384 : segment 0 16384 = true := join_segments (i := 0) (a := 8192) (b := 8192) price0_8192 price8192_16384
theorem price16384_32768 : segment 16384 16384 = true := join_segments (i := 16384) (a := 8192) (b := 8192) price16384_24576 price24576_32768
theorem price32768_49152 : segment 32768 16384 = true := join_segments (i := 32768) (a := 8192) (b := 8192) price32768_40960 price40960_49152
theorem price49152_65536 : segment 49152 16384 = true := join_segments (i := 49152) (a := 8192) (b := 8192) price49152_57344 price57344_65536
theorem price65536_81920 : segment 65536 16384 = true := join_segments (i := 65536) (a := 8192) (b := 8192) price65536_73728 price73728_81920
theorem price81920_98282 : segment 81920 16362 = true := join_segments (i := 81920) (a := 8192) (b := 8170) price81920_90112 price90112_98282
theorem price0_32768 : segment 0 32768 = true := join_segments (i := 0) (a := 16384) (b := 16384) price0_16384 price16384_32768
theorem price32768_65536 : segment 32768 32768 = true := join_segments (i := 32768) (a := 16384) (b := 16384) price32768_49152 price49152_65536
theorem price65536_98282 : segment 65536 32746 = true := join_segments (i := 65536) (a := 16384) (b := 16362) price65536_81920 price81920_98282
theorem price0_65536 : segment 0 65536 = true := join_segments (i := 0) (a := 32768) (b := 32768) price0_32768 price32768_65536
theorem price0_98282 : segment 0 98282 = true := join_segments (i := 0) (a := 65536) (b := 32746) price0_65536 price65536_98282

theorem dispatch (u : Due) {Y : Config} {q : ℕ} (h : Census.State Y q)
    (hb : Compatible Y q) (hn : ¬Census.Full Y q)
    (m : Census.split.has q) : Census.weak.has q :=
  close price0_98282 u h hb hn m

#print axioms dispatch
end T22.Price.Dispatch
