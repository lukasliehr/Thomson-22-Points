import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price53248_53376 : segment 53248 128 = true := by decide +kernel
theorem price53376_53504 : segment 53376 128 = true := by decide +kernel
theorem price53504_53632 : segment 53504 128 = true := by decide +kernel
theorem price53632_53760 : segment 53632 128 = true := by decide +kernel
theorem price53760_53888 : segment 53760 128 = true := by decide +kernel
theorem price53888_54016 : segment 53888 128 = true := by decide +kernel
theorem price54016_54144 : segment 54016 128 = true := by decide +kernel
theorem price54144_54272 : segment 54144 128 = true := by decide +kernel
theorem price54272_54400 : segment 54272 128 = true := by decide +kernel
theorem price54400_54528 : segment 54400 128 = true := by decide +kernel
theorem price54528_54656 : segment 54528 128 = true := by decide +kernel
theorem price54656_54784 : segment 54656 128 = true := by decide +kernel
theorem price54784_54912 : segment 54784 128 = true := by decide +kernel
theorem price54912_55040 : segment 54912 128 = true := by decide +kernel
theorem price55040_55168 : segment 55040 128 = true := by decide +kernel
theorem price55168_55296 : segment 55168 128 = true := by decide +kernel
theorem price55296_55424 : segment 55296 128 = true := by decide +kernel
theorem price55424_55552 : segment 55424 128 = true := by decide +kernel
theorem price55552_55680 : segment 55552 128 = true := by decide +kernel
theorem price55680_55808 : segment 55680 128 = true := by decide +kernel
theorem price55808_55936 : segment 55808 128 = true := by decide +kernel
theorem price55936_56064 : segment 55936 128 = true := by decide +kernel
theorem price56064_56192 : segment 56064 128 = true := by decide +kernel
theorem price56192_56320 : segment 56192 128 = true := by decide +kernel
theorem price56320_56448 : segment 56320 128 = true := by decide +kernel
theorem price56448_56576 : segment 56448 128 = true := by decide +kernel
theorem price56576_56704 : segment 56576 128 = true := by decide +kernel
theorem price56704_56832 : segment 56704 128 = true := by decide +kernel
theorem price56832_56960 : segment 56832 128 = true := by decide +kernel
theorem price56960_57088 : segment 56960 128 = true := by decide +kernel
theorem price57088_57216 : segment 57088 128 = true := by decide +kernel
theorem price57216_57344 : segment 57216 128 = true := by decide +kernel
theorem price53248_53504 : segment 53248 256 = true := join_segments (i := 53248) (a := 128) (b := 128) price53248_53376 price53376_53504
theorem price53504_53760 : segment 53504 256 = true := join_segments (i := 53504) (a := 128) (b := 128) price53504_53632 price53632_53760
theorem price53760_54016 : segment 53760 256 = true := join_segments (i := 53760) (a := 128) (b := 128) price53760_53888 price53888_54016
theorem price54016_54272 : segment 54016 256 = true := join_segments (i := 54016) (a := 128) (b := 128) price54016_54144 price54144_54272
theorem price54272_54528 : segment 54272 256 = true := join_segments (i := 54272) (a := 128) (b := 128) price54272_54400 price54400_54528
theorem price54528_54784 : segment 54528 256 = true := join_segments (i := 54528) (a := 128) (b := 128) price54528_54656 price54656_54784
theorem price54784_55040 : segment 54784 256 = true := join_segments (i := 54784) (a := 128) (b := 128) price54784_54912 price54912_55040
theorem price55040_55296 : segment 55040 256 = true := join_segments (i := 55040) (a := 128) (b := 128) price55040_55168 price55168_55296
theorem price55296_55552 : segment 55296 256 = true := join_segments (i := 55296) (a := 128) (b := 128) price55296_55424 price55424_55552
theorem price55552_55808 : segment 55552 256 = true := join_segments (i := 55552) (a := 128) (b := 128) price55552_55680 price55680_55808
theorem price55808_56064 : segment 55808 256 = true := join_segments (i := 55808) (a := 128) (b := 128) price55808_55936 price55936_56064
theorem price56064_56320 : segment 56064 256 = true := join_segments (i := 56064) (a := 128) (b := 128) price56064_56192 price56192_56320
theorem price56320_56576 : segment 56320 256 = true := join_segments (i := 56320) (a := 128) (b := 128) price56320_56448 price56448_56576
theorem price56576_56832 : segment 56576 256 = true := join_segments (i := 56576) (a := 128) (b := 128) price56576_56704 price56704_56832
theorem price56832_57088 : segment 56832 256 = true := join_segments (i := 56832) (a := 128) (b := 128) price56832_56960 price56960_57088
theorem price57088_57344 : segment 57088 256 = true := join_segments (i := 57088) (a := 128) (b := 128) price57088_57216 price57216_57344
theorem price53248_53760 : segment 53248 512 = true := join_segments (i := 53248) (a := 256) (b := 256) price53248_53504 price53504_53760
theorem price53760_54272 : segment 53760 512 = true := join_segments (i := 53760) (a := 256) (b := 256) price53760_54016 price54016_54272
theorem price54272_54784 : segment 54272 512 = true := join_segments (i := 54272) (a := 256) (b := 256) price54272_54528 price54528_54784
theorem price54784_55296 : segment 54784 512 = true := join_segments (i := 54784) (a := 256) (b := 256) price54784_55040 price55040_55296
theorem price55296_55808 : segment 55296 512 = true := join_segments (i := 55296) (a := 256) (b := 256) price55296_55552 price55552_55808
theorem price55808_56320 : segment 55808 512 = true := join_segments (i := 55808) (a := 256) (b := 256) price55808_56064 price56064_56320
theorem price56320_56832 : segment 56320 512 = true := join_segments (i := 56320) (a := 256) (b := 256) price56320_56576 price56576_56832
theorem price56832_57344 : segment 56832 512 = true := join_segments (i := 56832) (a := 256) (b := 256) price56832_57088 price57088_57344
theorem price53248_54272 : segment 53248 1024 = true := join_segments (i := 53248) (a := 512) (b := 512) price53248_53760 price53760_54272
theorem price54272_55296 : segment 54272 1024 = true := join_segments (i := 54272) (a := 512) (b := 512) price54272_54784 price54784_55296
theorem price55296_56320 : segment 55296 1024 = true := join_segments (i := 55296) (a := 512) (b := 512) price55296_55808 price55808_56320
theorem price56320_57344 : segment 56320 1024 = true := join_segments (i := 56320) (a := 512) (b := 512) price56320_56832 price56832_57344
theorem price53248_55296 : segment 53248 2048 = true := join_segments (i := 53248) (a := 1024) (b := 1024) price53248_54272 price54272_55296
theorem price55296_57344 : segment 55296 2048 = true := join_segments (i := 55296) (a := 1024) (b := 1024) price55296_56320 price56320_57344
theorem price53248_57344 : segment 53248 4096 = true := join_segments (i := 53248) (a := 2048) (b := 2048) price53248_55296 price55296_57344
end T22.Price.Dispatch
