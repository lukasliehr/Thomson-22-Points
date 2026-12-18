import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price86016_86144 : segment 86016 128 = true := by decide +kernel
theorem price86144_86272 : segment 86144 128 = true := by decide +kernel
theorem price86272_86400 : segment 86272 128 = true := by decide +kernel
theorem price86400_86528 : segment 86400 128 = true := by decide +kernel
theorem price86528_86656 : segment 86528 128 = true := by decide +kernel
theorem price86656_86784 : segment 86656 128 = true := by decide +kernel
theorem price86784_86912 : segment 86784 128 = true := by decide +kernel
theorem price86912_87040 : segment 86912 128 = true := by decide +kernel
theorem price87040_87168 : segment 87040 128 = true := by decide +kernel
theorem price87168_87296 : segment 87168 128 = true := by decide +kernel
theorem price87296_87424 : segment 87296 128 = true := by decide +kernel
theorem price87424_87552 : segment 87424 128 = true := by decide +kernel
theorem price87552_87680 : segment 87552 128 = true := by decide +kernel
theorem price87680_87808 : segment 87680 128 = true := by decide +kernel
theorem price87808_87936 : segment 87808 128 = true := by decide +kernel
theorem price87936_88064 : segment 87936 128 = true := by decide +kernel
theorem price88064_88192 : segment 88064 128 = true := by decide +kernel
theorem price88192_88320 : segment 88192 128 = true := by decide +kernel
theorem price88320_88448 : segment 88320 128 = true := by decide +kernel
theorem price88448_88576 : segment 88448 128 = true := by decide +kernel
theorem price88576_88704 : segment 88576 128 = true := by decide +kernel
theorem price88704_88832 : segment 88704 128 = true := by decide +kernel
theorem price88832_88960 : segment 88832 128 = true := by decide +kernel
theorem price88960_89088 : segment 88960 128 = true := by decide +kernel
theorem price89088_89216 : segment 89088 128 = true := by decide +kernel
theorem price89216_89344 : segment 89216 128 = true := by decide +kernel
theorem price89344_89472 : segment 89344 128 = true := by decide +kernel
theorem price89472_89600 : segment 89472 128 = true := by decide +kernel
theorem price89600_89728 : segment 89600 128 = true := by decide +kernel
theorem price89728_89856 : segment 89728 128 = true := by decide +kernel
theorem price89856_89984 : segment 89856 128 = true := by decide +kernel
theorem price89984_90112 : segment 89984 128 = true := by decide +kernel
theorem price86016_86272 : segment 86016 256 = true := join_segments (i := 86016) (a := 128) (b := 128) price86016_86144 price86144_86272
theorem price86272_86528 : segment 86272 256 = true := join_segments (i := 86272) (a := 128) (b := 128) price86272_86400 price86400_86528
theorem price86528_86784 : segment 86528 256 = true := join_segments (i := 86528) (a := 128) (b := 128) price86528_86656 price86656_86784
theorem price86784_87040 : segment 86784 256 = true := join_segments (i := 86784) (a := 128) (b := 128) price86784_86912 price86912_87040
theorem price87040_87296 : segment 87040 256 = true := join_segments (i := 87040) (a := 128) (b := 128) price87040_87168 price87168_87296
theorem price87296_87552 : segment 87296 256 = true := join_segments (i := 87296) (a := 128) (b := 128) price87296_87424 price87424_87552
theorem price87552_87808 : segment 87552 256 = true := join_segments (i := 87552) (a := 128) (b := 128) price87552_87680 price87680_87808
theorem price87808_88064 : segment 87808 256 = true := join_segments (i := 87808) (a := 128) (b := 128) price87808_87936 price87936_88064
theorem price88064_88320 : segment 88064 256 = true := join_segments (i := 88064) (a := 128) (b := 128) price88064_88192 price88192_88320
theorem price88320_88576 : segment 88320 256 = true := join_segments (i := 88320) (a := 128) (b := 128) price88320_88448 price88448_88576
theorem price88576_88832 : segment 88576 256 = true := join_segments (i := 88576) (a := 128) (b := 128) price88576_88704 price88704_88832
theorem price88832_89088 : segment 88832 256 = true := join_segments (i := 88832) (a := 128) (b := 128) price88832_88960 price88960_89088
theorem price89088_89344 : segment 89088 256 = true := join_segments (i := 89088) (a := 128) (b := 128) price89088_89216 price89216_89344
theorem price89344_89600 : segment 89344 256 = true := join_segments (i := 89344) (a := 128) (b := 128) price89344_89472 price89472_89600
theorem price89600_89856 : segment 89600 256 = true := join_segments (i := 89600) (a := 128) (b := 128) price89600_89728 price89728_89856
theorem price89856_90112 : segment 89856 256 = true := join_segments (i := 89856) (a := 128) (b := 128) price89856_89984 price89984_90112
theorem price86016_86528 : segment 86016 512 = true := join_segments (i := 86016) (a := 256) (b := 256) price86016_86272 price86272_86528
theorem price86528_87040 : segment 86528 512 = true := join_segments (i := 86528) (a := 256) (b := 256) price86528_86784 price86784_87040
theorem price87040_87552 : segment 87040 512 = true := join_segments (i := 87040) (a := 256) (b := 256) price87040_87296 price87296_87552
theorem price87552_88064 : segment 87552 512 = true := join_segments (i := 87552) (a := 256) (b := 256) price87552_87808 price87808_88064
theorem price88064_88576 : segment 88064 512 = true := join_segments (i := 88064) (a := 256) (b := 256) price88064_88320 price88320_88576
theorem price88576_89088 : segment 88576 512 = true := join_segments (i := 88576) (a := 256) (b := 256) price88576_88832 price88832_89088
theorem price89088_89600 : segment 89088 512 = true := join_segments (i := 89088) (a := 256) (b := 256) price89088_89344 price89344_89600
theorem price89600_90112 : segment 89600 512 = true := join_segments (i := 89600) (a := 256) (b := 256) price89600_89856 price89856_90112
theorem price86016_87040 : segment 86016 1024 = true := join_segments (i := 86016) (a := 512) (b := 512) price86016_86528 price86528_87040
theorem price87040_88064 : segment 87040 1024 = true := join_segments (i := 87040) (a := 512) (b := 512) price87040_87552 price87552_88064
theorem price88064_89088 : segment 88064 1024 = true := join_segments (i := 88064) (a := 512) (b := 512) price88064_88576 price88576_89088
theorem price89088_90112 : segment 89088 1024 = true := join_segments (i := 89088) (a := 512) (b := 512) price89088_89600 price89600_90112
theorem price86016_88064 : segment 86016 2048 = true := join_segments (i := 86016) (a := 1024) (b := 1024) price86016_87040 price87040_88064
theorem price88064_90112 : segment 88064 2048 = true := join_segments (i := 88064) (a := 1024) (b := 1024) price88064_89088 price89088_90112
theorem price86016_90112 : segment 86016 4096 = true := join_segments (i := 86016) (a := 2048) (b := 2048) price86016_88064 price88064_90112
end T22.Price.Dispatch
