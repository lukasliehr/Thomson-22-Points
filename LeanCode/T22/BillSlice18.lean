import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price73728_73856 : segment 73728 128 = true := by decide +kernel
theorem price73856_73984 : segment 73856 128 = true := by decide +kernel
theorem price73984_74112 : segment 73984 128 = true := by decide +kernel
theorem price74112_74240 : segment 74112 128 = true := by decide +kernel
theorem price74240_74368 : segment 74240 128 = true := by decide +kernel
theorem price74368_74496 : segment 74368 128 = true := by decide +kernel
theorem price74496_74624 : segment 74496 128 = true := by decide +kernel
theorem price74624_74752 : segment 74624 128 = true := by decide +kernel
theorem price74752_74880 : segment 74752 128 = true := by decide +kernel
theorem price74880_75008 : segment 74880 128 = true := by decide +kernel
theorem price75008_75136 : segment 75008 128 = true := by decide +kernel
theorem price75136_75264 : segment 75136 128 = true := by decide +kernel
theorem price75264_75392 : segment 75264 128 = true := by decide +kernel
theorem price75392_75520 : segment 75392 128 = true := by decide +kernel
theorem price75520_75648 : segment 75520 128 = true := by decide +kernel
theorem price75648_75776 : segment 75648 128 = true := by decide +kernel
theorem price75776_75904 : segment 75776 128 = true := by decide +kernel
theorem price75904_76032 : segment 75904 128 = true := by decide +kernel
theorem price76032_76160 : segment 76032 128 = true := by decide +kernel
theorem price76160_76288 : segment 76160 128 = true := by decide +kernel
theorem price76288_76416 : segment 76288 128 = true := by decide +kernel
theorem price76416_76544 : segment 76416 128 = true := by decide +kernel
theorem price76544_76672 : segment 76544 128 = true := by decide +kernel
theorem price76672_76800 : segment 76672 128 = true := by decide +kernel
theorem price76800_76928 : segment 76800 128 = true := by decide +kernel
theorem price76928_77056 : segment 76928 128 = true := by decide +kernel
theorem price77056_77184 : segment 77056 128 = true := by decide +kernel
theorem price77184_77312 : segment 77184 128 = true := by decide +kernel
theorem price77312_77440 : segment 77312 128 = true := by decide +kernel
theorem price77440_77568 : segment 77440 128 = true := by decide +kernel
theorem price77568_77696 : segment 77568 128 = true := by decide +kernel
theorem price77696_77824 : segment 77696 128 = true := by decide +kernel
theorem price73728_73984 : segment 73728 256 = true := join_segments (i := 73728) (a := 128) (b := 128) price73728_73856 price73856_73984
theorem price73984_74240 : segment 73984 256 = true := join_segments (i := 73984) (a := 128) (b := 128) price73984_74112 price74112_74240
theorem price74240_74496 : segment 74240 256 = true := join_segments (i := 74240) (a := 128) (b := 128) price74240_74368 price74368_74496
theorem price74496_74752 : segment 74496 256 = true := join_segments (i := 74496) (a := 128) (b := 128) price74496_74624 price74624_74752
theorem price74752_75008 : segment 74752 256 = true := join_segments (i := 74752) (a := 128) (b := 128) price74752_74880 price74880_75008
theorem price75008_75264 : segment 75008 256 = true := join_segments (i := 75008) (a := 128) (b := 128) price75008_75136 price75136_75264
theorem price75264_75520 : segment 75264 256 = true := join_segments (i := 75264) (a := 128) (b := 128) price75264_75392 price75392_75520
theorem price75520_75776 : segment 75520 256 = true := join_segments (i := 75520) (a := 128) (b := 128) price75520_75648 price75648_75776
theorem price75776_76032 : segment 75776 256 = true := join_segments (i := 75776) (a := 128) (b := 128) price75776_75904 price75904_76032
theorem price76032_76288 : segment 76032 256 = true := join_segments (i := 76032) (a := 128) (b := 128) price76032_76160 price76160_76288
theorem price76288_76544 : segment 76288 256 = true := join_segments (i := 76288) (a := 128) (b := 128) price76288_76416 price76416_76544
theorem price76544_76800 : segment 76544 256 = true := join_segments (i := 76544) (a := 128) (b := 128) price76544_76672 price76672_76800
theorem price76800_77056 : segment 76800 256 = true := join_segments (i := 76800) (a := 128) (b := 128) price76800_76928 price76928_77056
theorem price77056_77312 : segment 77056 256 = true := join_segments (i := 77056) (a := 128) (b := 128) price77056_77184 price77184_77312
theorem price77312_77568 : segment 77312 256 = true := join_segments (i := 77312) (a := 128) (b := 128) price77312_77440 price77440_77568
theorem price77568_77824 : segment 77568 256 = true := join_segments (i := 77568) (a := 128) (b := 128) price77568_77696 price77696_77824
theorem price73728_74240 : segment 73728 512 = true := join_segments (i := 73728) (a := 256) (b := 256) price73728_73984 price73984_74240
theorem price74240_74752 : segment 74240 512 = true := join_segments (i := 74240) (a := 256) (b := 256) price74240_74496 price74496_74752
theorem price74752_75264 : segment 74752 512 = true := join_segments (i := 74752) (a := 256) (b := 256) price74752_75008 price75008_75264
theorem price75264_75776 : segment 75264 512 = true := join_segments (i := 75264) (a := 256) (b := 256) price75264_75520 price75520_75776
theorem price75776_76288 : segment 75776 512 = true := join_segments (i := 75776) (a := 256) (b := 256) price75776_76032 price76032_76288
theorem price76288_76800 : segment 76288 512 = true := join_segments (i := 76288) (a := 256) (b := 256) price76288_76544 price76544_76800
theorem price76800_77312 : segment 76800 512 = true := join_segments (i := 76800) (a := 256) (b := 256) price76800_77056 price77056_77312
theorem price77312_77824 : segment 77312 512 = true := join_segments (i := 77312) (a := 256) (b := 256) price77312_77568 price77568_77824
theorem price73728_74752 : segment 73728 1024 = true := join_segments (i := 73728) (a := 512) (b := 512) price73728_74240 price74240_74752
theorem price74752_75776 : segment 74752 1024 = true := join_segments (i := 74752) (a := 512) (b := 512) price74752_75264 price75264_75776
theorem price75776_76800 : segment 75776 1024 = true := join_segments (i := 75776) (a := 512) (b := 512) price75776_76288 price76288_76800
theorem price76800_77824 : segment 76800 1024 = true := join_segments (i := 76800) (a := 512) (b := 512) price76800_77312 price77312_77824
theorem price73728_75776 : segment 73728 2048 = true := join_segments (i := 73728) (a := 1024) (b := 1024) price73728_74752 price74752_75776
theorem price75776_77824 : segment 75776 2048 = true := join_segments (i := 75776) (a := 1024) (b := 1024) price75776_76800 price76800_77824
theorem price73728_77824 : segment 73728 4096 = true := join_segments (i := 73728) (a := 2048) (b := 2048) price73728_75776 price75776_77824
end T22.Price.Dispatch
