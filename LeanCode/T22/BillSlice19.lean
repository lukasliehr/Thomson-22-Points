import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price77824_77952 : segment 77824 128 = true := by decide +kernel
theorem price77952_78080 : segment 77952 128 = true := by decide +kernel
theorem price78080_78208 : segment 78080 128 = true := by decide +kernel
theorem price78208_78336 : segment 78208 128 = true := by decide +kernel
theorem price78336_78464 : segment 78336 128 = true := by decide +kernel
theorem price78464_78592 : segment 78464 128 = true := by decide +kernel
theorem price78592_78720 : segment 78592 128 = true := by decide +kernel
theorem price78720_78848 : segment 78720 128 = true := by decide +kernel
theorem price78848_78976 : segment 78848 128 = true := by decide +kernel
theorem price78976_79104 : segment 78976 128 = true := by decide +kernel
theorem price79104_79232 : segment 79104 128 = true := by decide +kernel
theorem price79232_79360 : segment 79232 128 = true := by decide +kernel
theorem price79360_79488 : segment 79360 128 = true := by decide +kernel
theorem price79488_79616 : segment 79488 128 = true := by decide +kernel
theorem price79616_79744 : segment 79616 128 = true := by decide +kernel
theorem price79744_79872 : segment 79744 128 = true := by decide +kernel
theorem price79872_80000 : segment 79872 128 = true := by decide +kernel
theorem price80000_80128 : segment 80000 128 = true := by decide +kernel
theorem price80128_80256 : segment 80128 128 = true := by decide +kernel
theorem price80256_80384 : segment 80256 128 = true := by decide +kernel
theorem price80384_80512 : segment 80384 128 = true := by decide +kernel
theorem price80512_80640 : segment 80512 128 = true := by decide +kernel
theorem price80640_80768 : segment 80640 128 = true := by decide +kernel
theorem price80768_80896 : segment 80768 128 = true := by decide +kernel
theorem price80896_81024 : segment 80896 128 = true := by decide +kernel
theorem price81024_81152 : segment 81024 128 = true := by decide +kernel
theorem price81152_81280 : segment 81152 128 = true := by decide +kernel
theorem price81280_81408 : segment 81280 128 = true := by decide +kernel
theorem price81408_81536 : segment 81408 128 = true := by decide +kernel
theorem price81536_81664 : segment 81536 128 = true := by decide +kernel
theorem price81664_81792 : segment 81664 128 = true := by decide +kernel
theorem price81792_81920 : segment 81792 128 = true := by decide +kernel
theorem price77824_78080 : segment 77824 256 = true := join_segments (i := 77824) (a := 128) (b := 128) price77824_77952 price77952_78080
theorem price78080_78336 : segment 78080 256 = true := join_segments (i := 78080) (a := 128) (b := 128) price78080_78208 price78208_78336
theorem price78336_78592 : segment 78336 256 = true := join_segments (i := 78336) (a := 128) (b := 128) price78336_78464 price78464_78592
theorem price78592_78848 : segment 78592 256 = true := join_segments (i := 78592) (a := 128) (b := 128) price78592_78720 price78720_78848
theorem price78848_79104 : segment 78848 256 = true := join_segments (i := 78848) (a := 128) (b := 128) price78848_78976 price78976_79104
theorem price79104_79360 : segment 79104 256 = true := join_segments (i := 79104) (a := 128) (b := 128) price79104_79232 price79232_79360
theorem price79360_79616 : segment 79360 256 = true := join_segments (i := 79360) (a := 128) (b := 128) price79360_79488 price79488_79616
theorem price79616_79872 : segment 79616 256 = true := join_segments (i := 79616) (a := 128) (b := 128) price79616_79744 price79744_79872
theorem price79872_80128 : segment 79872 256 = true := join_segments (i := 79872) (a := 128) (b := 128) price79872_80000 price80000_80128
theorem price80128_80384 : segment 80128 256 = true := join_segments (i := 80128) (a := 128) (b := 128) price80128_80256 price80256_80384
theorem price80384_80640 : segment 80384 256 = true := join_segments (i := 80384) (a := 128) (b := 128) price80384_80512 price80512_80640
theorem price80640_80896 : segment 80640 256 = true := join_segments (i := 80640) (a := 128) (b := 128) price80640_80768 price80768_80896
theorem price80896_81152 : segment 80896 256 = true := join_segments (i := 80896) (a := 128) (b := 128) price80896_81024 price81024_81152
theorem price81152_81408 : segment 81152 256 = true := join_segments (i := 81152) (a := 128) (b := 128) price81152_81280 price81280_81408
theorem price81408_81664 : segment 81408 256 = true := join_segments (i := 81408) (a := 128) (b := 128) price81408_81536 price81536_81664
theorem price81664_81920 : segment 81664 256 = true := join_segments (i := 81664) (a := 128) (b := 128) price81664_81792 price81792_81920
theorem price77824_78336 : segment 77824 512 = true := join_segments (i := 77824) (a := 256) (b := 256) price77824_78080 price78080_78336
theorem price78336_78848 : segment 78336 512 = true := join_segments (i := 78336) (a := 256) (b := 256) price78336_78592 price78592_78848
theorem price78848_79360 : segment 78848 512 = true := join_segments (i := 78848) (a := 256) (b := 256) price78848_79104 price79104_79360
theorem price79360_79872 : segment 79360 512 = true := join_segments (i := 79360) (a := 256) (b := 256) price79360_79616 price79616_79872
theorem price79872_80384 : segment 79872 512 = true := join_segments (i := 79872) (a := 256) (b := 256) price79872_80128 price80128_80384
theorem price80384_80896 : segment 80384 512 = true := join_segments (i := 80384) (a := 256) (b := 256) price80384_80640 price80640_80896
theorem price80896_81408 : segment 80896 512 = true := join_segments (i := 80896) (a := 256) (b := 256) price80896_81152 price81152_81408
theorem price81408_81920 : segment 81408 512 = true := join_segments (i := 81408) (a := 256) (b := 256) price81408_81664 price81664_81920
theorem price77824_78848 : segment 77824 1024 = true := join_segments (i := 77824) (a := 512) (b := 512) price77824_78336 price78336_78848
theorem price78848_79872 : segment 78848 1024 = true := join_segments (i := 78848) (a := 512) (b := 512) price78848_79360 price79360_79872
theorem price79872_80896 : segment 79872 1024 = true := join_segments (i := 79872) (a := 512) (b := 512) price79872_80384 price80384_80896
theorem price80896_81920 : segment 80896 1024 = true := join_segments (i := 80896) (a := 512) (b := 512) price80896_81408 price81408_81920
theorem price77824_79872 : segment 77824 2048 = true := join_segments (i := 77824) (a := 1024) (b := 1024) price77824_78848 price78848_79872
theorem price79872_81920 : segment 79872 2048 = true := join_segments (i := 79872) (a := 1024) (b := 1024) price79872_80896 price80896_81920
theorem price77824_81920 : segment 77824 4096 = true := join_segments (i := 77824) (a := 2048) (b := 2048) price77824_79872 price79872_81920
end T22.Price.Dispatch
