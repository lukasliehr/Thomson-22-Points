import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price57344_57472 : segment 57344 128 = true := by decide +kernel
theorem price57472_57600 : segment 57472 128 = true := by decide +kernel
theorem price57600_57728 : segment 57600 128 = true := by decide +kernel
theorem price57728_57856 : segment 57728 128 = true := by decide +kernel
theorem price57856_57984 : segment 57856 128 = true := by decide +kernel
theorem price57984_58112 : segment 57984 128 = true := by decide +kernel
theorem price58112_58240 : segment 58112 128 = true := by decide +kernel
theorem price58240_58368 : segment 58240 128 = true := by decide +kernel
theorem price58368_58496 : segment 58368 128 = true := by decide +kernel
theorem price58496_58624 : segment 58496 128 = true := by decide +kernel
theorem price58624_58752 : segment 58624 128 = true := by decide +kernel
theorem price58752_58880 : segment 58752 128 = true := by decide +kernel
theorem price58880_59008 : segment 58880 128 = true := by decide +kernel
theorem price59008_59136 : segment 59008 128 = true := by decide +kernel
theorem price59136_59264 : segment 59136 128 = true := by decide +kernel
theorem price59264_59392 : segment 59264 128 = true := by decide +kernel
theorem price59392_59520 : segment 59392 128 = true := by decide +kernel
theorem price59520_59648 : segment 59520 128 = true := by decide +kernel
theorem price59648_59776 : segment 59648 128 = true := by decide +kernel
theorem price59776_59904 : segment 59776 128 = true := by decide +kernel
theorem price59904_60032 : segment 59904 128 = true := by decide +kernel
theorem price60032_60160 : segment 60032 128 = true := by decide +kernel
theorem price60160_60288 : segment 60160 128 = true := by decide +kernel
theorem price60288_60416 : segment 60288 128 = true := by decide +kernel
theorem price60416_60544 : segment 60416 128 = true := by decide +kernel
theorem price60544_60672 : segment 60544 128 = true := by decide +kernel
theorem price60672_60800 : segment 60672 128 = true := by decide +kernel
theorem price60800_60928 : segment 60800 128 = true := by decide +kernel
theorem price60928_61056 : segment 60928 128 = true := by decide +kernel
theorem price61056_61184 : segment 61056 128 = true := by decide +kernel
theorem price61184_61312 : segment 61184 128 = true := by decide +kernel
theorem price61312_61440 : segment 61312 128 = true := by decide +kernel
theorem price57344_57600 : segment 57344 256 = true := join_segments (i := 57344) (a := 128) (b := 128) price57344_57472 price57472_57600
theorem price57600_57856 : segment 57600 256 = true := join_segments (i := 57600) (a := 128) (b := 128) price57600_57728 price57728_57856
theorem price57856_58112 : segment 57856 256 = true := join_segments (i := 57856) (a := 128) (b := 128) price57856_57984 price57984_58112
theorem price58112_58368 : segment 58112 256 = true := join_segments (i := 58112) (a := 128) (b := 128) price58112_58240 price58240_58368
theorem price58368_58624 : segment 58368 256 = true := join_segments (i := 58368) (a := 128) (b := 128) price58368_58496 price58496_58624
theorem price58624_58880 : segment 58624 256 = true := join_segments (i := 58624) (a := 128) (b := 128) price58624_58752 price58752_58880
theorem price58880_59136 : segment 58880 256 = true := join_segments (i := 58880) (a := 128) (b := 128) price58880_59008 price59008_59136
theorem price59136_59392 : segment 59136 256 = true := join_segments (i := 59136) (a := 128) (b := 128) price59136_59264 price59264_59392
theorem price59392_59648 : segment 59392 256 = true := join_segments (i := 59392) (a := 128) (b := 128) price59392_59520 price59520_59648
theorem price59648_59904 : segment 59648 256 = true := join_segments (i := 59648) (a := 128) (b := 128) price59648_59776 price59776_59904
theorem price59904_60160 : segment 59904 256 = true := join_segments (i := 59904) (a := 128) (b := 128) price59904_60032 price60032_60160
theorem price60160_60416 : segment 60160 256 = true := join_segments (i := 60160) (a := 128) (b := 128) price60160_60288 price60288_60416
theorem price60416_60672 : segment 60416 256 = true := join_segments (i := 60416) (a := 128) (b := 128) price60416_60544 price60544_60672
theorem price60672_60928 : segment 60672 256 = true := join_segments (i := 60672) (a := 128) (b := 128) price60672_60800 price60800_60928
theorem price60928_61184 : segment 60928 256 = true := join_segments (i := 60928) (a := 128) (b := 128) price60928_61056 price61056_61184
theorem price61184_61440 : segment 61184 256 = true := join_segments (i := 61184) (a := 128) (b := 128) price61184_61312 price61312_61440
theorem price57344_57856 : segment 57344 512 = true := join_segments (i := 57344) (a := 256) (b := 256) price57344_57600 price57600_57856
theorem price57856_58368 : segment 57856 512 = true := join_segments (i := 57856) (a := 256) (b := 256) price57856_58112 price58112_58368
theorem price58368_58880 : segment 58368 512 = true := join_segments (i := 58368) (a := 256) (b := 256) price58368_58624 price58624_58880
theorem price58880_59392 : segment 58880 512 = true := join_segments (i := 58880) (a := 256) (b := 256) price58880_59136 price59136_59392
theorem price59392_59904 : segment 59392 512 = true := join_segments (i := 59392) (a := 256) (b := 256) price59392_59648 price59648_59904
theorem price59904_60416 : segment 59904 512 = true := join_segments (i := 59904) (a := 256) (b := 256) price59904_60160 price60160_60416
theorem price60416_60928 : segment 60416 512 = true := join_segments (i := 60416) (a := 256) (b := 256) price60416_60672 price60672_60928
theorem price60928_61440 : segment 60928 512 = true := join_segments (i := 60928) (a := 256) (b := 256) price60928_61184 price61184_61440
theorem price57344_58368 : segment 57344 1024 = true := join_segments (i := 57344) (a := 512) (b := 512) price57344_57856 price57856_58368
theorem price58368_59392 : segment 58368 1024 = true := join_segments (i := 58368) (a := 512) (b := 512) price58368_58880 price58880_59392
theorem price59392_60416 : segment 59392 1024 = true := join_segments (i := 59392) (a := 512) (b := 512) price59392_59904 price59904_60416
theorem price60416_61440 : segment 60416 1024 = true := join_segments (i := 60416) (a := 512) (b := 512) price60416_60928 price60928_61440
theorem price57344_59392 : segment 57344 2048 = true := join_segments (i := 57344) (a := 1024) (b := 1024) price57344_58368 price58368_59392
theorem price59392_61440 : segment 59392 2048 = true := join_segments (i := 59392) (a := 1024) (b := 1024) price59392_60416 price60416_61440
theorem price57344_61440 : segment 57344 4096 = true := join_segments (i := 57344) (a := 2048) (b := 2048) price57344_59392 price59392_61440
end T22.Price.Dispatch
