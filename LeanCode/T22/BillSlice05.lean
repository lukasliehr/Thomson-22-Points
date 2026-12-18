import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price20480_20608 : segment 20480 128 = true := by decide +kernel
theorem price20608_20736 : segment 20608 128 = true := by decide +kernel
theorem price20736_20864 : segment 20736 128 = true := by decide +kernel
theorem price20864_20992 : segment 20864 128 = true := by decide +kernel
theorem price20992_21120 : segment 20992 128 = true := by decide +kernel
theorem price21120_21248 : segment 21120 128 = true := by decide +kernel
theorem price21248_21376 : segment 21248 128 = true := by decide +kernel
theorem price21376_21504 : segment 21376 128 = true := by decide +kernel
theorem price21504_21632 : segment 21504 128 = true := by decide +kernel
theorem price21632_21760 : segment 21632 128 = true := by decide +kernel
theorem price21760_21888 : segment 21760 128 = true := by decide +kernel
theorem price21888_22016 : segment 21888 128 = true := by decide +kernel
theorem price22016_22144 : segment 22016 128 = true := by decide +kernel
theorem price22144_22272 : segment 22144 128 = true := by decide +kernel
theorem price22272_22400 : segment 22272 128 = true := by decide +kernel
theorem price22400_22528 : segment 22400 128 = true := by decide +kernel
theorem price22528_22656 : segment 22528 128 = true := by decide +kernel
theorem price22656_22784 : segment 22656 128 = true := by decide +kernel
theorem price22784_22912 : segment 22784 128 = true := by decide +kernel
theorem price22912_23040 : segment 22912 128 = true := by decide +kernel
theorem price23040_23168 : segment 23040 128 = true := by decide +kernel
theorem price23168_23296 : segment 23168 128 = true := by decide +kernel
theorem price23296_23424 : segment 23296 128 = true := by decide +kernel
theorem price23424_23552 : segment 23424 128 = true := by decide +kernel
theorem price23552_23680 : segment 23552 128 = true := by decide +kernel
theorem price23680_23808 : segment 23680 128 = true := by decide +kernel
theorem price23808_23936 : segment 23808 128 = true := by decide +kernel
theorem price23936_24064 : segment 23936 128 = true := by decide +kernel
theorem price24064_24192 : segment 24064 128 = true := by decide +kernel
theorem price24192_24320 : segment 24192 128 = true := by decide +kernel
theorem price24320_24448 : segment 24320 128 = true := by decide +kernel
theorem price24448_24576 : segment 24448 128 = true := by decide +kernel
theorem price20480_20736 : segment 20480 256 = true := join_segments (i := 20480) (a := 128) (b := 128) price20480_20608 price20608_20736
theorem price20736_20992 : segment 20736 256 = true := join_segments (i := 20736) (a := 128) (b := 128) price20736_20864 price20864_20992
theorem price20992_21248 : segment 20992 256 = true := join_segments (i := 20992) (a := 128) (b := 128) price20992_21120 price21120_21248
theorem price21248_21504 : segment 21248 256 = true := join_segments (i := 21248) (a := 128) (b := 128) price21248_21376 price21376_21504
theorem price21504_21760 : segment 21504 256 = true := join_segments (i := 21504) (a := 128) (b := 128) price21504_21632 price21632_21760
theorem price21760_22016 : segment 21760 256 = true := join_segments (i := 21760) (a := 128) (b := 128) price21760_21888 price21888_22016
theorem price22016_22272 : segment 22016 256 = true := join_segments (i := 22016) (a := 128) (b := 128) price22016_22144 price22144_22272
theorem price22272_22528 : segment 22272 256 = true := join_segments (i := 22272) (a := 128) (b := 128) price22272_22400 price22400_22528
theorem price22528_22784 : segment 22528 256 = true := join_segments (i := 22528) (a := 128) (b := 128) price22528_22656 price22656_22784
theorem price22784_23040 : segment 22784 256 = true := join_segments (i := 22784) (a := 128) (b := 128) price22784_22912 price22912_23040
theorem price23040_23296 : segment 23040 256 = true := join_segments (i := 23040) (a := 128) (b := 128) price23040_23168 price23168_23296
theorem price23296_23552 : segment 23296 256 = true := join_segments (i := 23296) (a := 128) (b := 128) price23296_23424 price23424_23552
theorem price23552_23808 : segment 23552 256 = true := join_segments (i := 23552) (a := 128) (b := 128) price23552_23680 price23680_23808
theorem price23808_24064 : segment 23808 256 = true := join_segments (i := 23808) (a := 128) (b := 128) price23808_23936 price23936_24064
theorem price24064_24320 : segment 24064 256 = true := join_segments (i := 24064) (a := 128) (b := 128) price24064_24192 price24192_24320
theorem price24320_24576 : segment 24320 256 = true := join_segments (i := 24320) (a := 128) (b := 128) price24320_24448 price24448_24576
theorem price20480_20992 : segment 20480 512 = true := join_segments (i := 20480) (a := 256) (b := 256) price20480_20736 price20736_20992
theorem price20992_21504 : segment 20992 512 = true := join_segments (i := 20992) (a := 256) (b := 256) price20992_21248 price21248_21504
theorem price21504_22016 : segment 21504 512 = true := join_segments (i := 21504) (a := 256) (b := 256) price21504_21760 price21760_22016
theorem price22016_22528 : segment 22016 512 = true := join_segments (i := 22016) (a := 256) (b := 256) price22016_22272 price22272_22528
theorem price22528_23040 : segment 22528 512 = true := join_segments (i := 22528) (a := 256) (b := 256) price22528_22784 price22784_23040
theorem price23040_23552 : segment 23040 512 = true := join_segments (i := 23040) (a := 256) (b := 256) price23040_23296 price23296_23552
theorem price23552_24064 : segment 23552 512 = true := join_segments (i := 23552) (a := 256) (b := 256) price23552_23808 price23808_24064
theorem price24064_24576 : segment 24064 512 = true := join_segments (i := 24064) (a := 256) (b := 256) price24064_24320 price24320_24576
theorem price20480_21504 : segment 20480 1024 = true := join_segments (i := 20480) (a := 512) (b := 512) price20480_20992 price20992_21504
theorem price21504_22528 : segment 21504 1024 = true := join_segments (i := 21504) (a := 512) (b := 512) price21504_22016 price22016_22528
theorem price22528_23552 : segment 22528 1024 = true := join_segments (i := 22528) (a := 512) (b := 512) price22528_23040 price23040_23552
theorem price23552_24576 : segment 23552 1024 = true := join_segments (i := 23552) (a := 512) (b := 512) price23552_24064 price24064_24576
theorem price20480_22528 : segment 20480 2048 = true := join_segments (i := 20480) (a := 1024) (b := 1024) price20480_21504 price21504_22528
theorem price22528_24576 : segment 22528 2048 = true := join_segments (i := 22528) (a := 1024) (b := 1024) price22528_23552 price23552_24576
theorem price20480_24576 : segment 20480 4096 = true := join_segments (i := 20480) (a := 2048) (b := 2048) price20480_22528 price22528_24576
end T22.Price.Dispatch
