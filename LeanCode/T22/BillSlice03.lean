import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price12288_12416 : segment 12288 128 = true := by decide +kernel
theorem price12416_12544 : segment 12416 128 = true := by decide +kernel
theorem price12544_12672 : segment 12544 128 = true := by decide +kernel
theorem price12672_12800 : segment 12672 128 = true := by decide +kernel
theorem price12800_12928 : segment 12800 128 = true := by decide +kernel
theorem price12928_13056 : segment 12928 128 = true := by decide +kernel
theorem price13056_13184 : segment 13056 128 = true := by decide +kernel
theorem price13184_13312 : segment 13184 128 = true := by decide +kernel
theorem price13312_13440 : segment 13312 128 = true := by decide +kernel
theorem price13440_13568 : segment 13440 128 = true := by decide +kernel
theorem price13568_13696 : segment 13568 128 = true := by decide +kernel
theorem price13696_13824 : segment 13696 128 = true := by decide +kernel
theorem price13824_13952 : segment 13824 128 = true := by decide +kernel
theorem price13952_14080 : segment 13952 128 = true := by decide +kernel
theorem price14080_14208 : segment 14080 128 = true := by decide +kernel
theorem price14208_14336 : segment 14208 128 = true := by decide +kernel
theorem price14336_14464 : segment 14336 128 = true := by decide +kernel
theorem price14464_14592 : segment 14464 128 = true := by decide +kernel
theorem price14592_14720 : segment 14592 128 = true := by decide +kernel
theorem price14720_14848 : segment 14720 128 = true := by decide +kernel
theorem price14848_14976 : segment 14848 128 = true := by decide +kernel
theorem price14976_15104 : segment 14976 128 = true := by decide +kernel
theorem price15104_15232 : segment 15104 128 = true := by decide +kernel
theorem price15232_15360 : segment 15232 128 = true := by decide +kernel
theorem price15360_15488 : segment 15360 128 = true := by decide +kernel
theorem price15488_15616 : segment 15488 128 = true := by decide +kernel
theorem price15616_15744 : segment 15616 128 = true := by decide +kernel
theorem price15744_15872 : segment 15744 128 = true := by decide +kernel
theorem price15872_16000 : segment 15872 128 = true := by decide +kernel
theorem price16000_16128 : segment 16000 128 = true := by decide +kernel
theorem price16128_16256 : segment 16128 128 = true := by decide +kernel
theorem price16256_16384 : segment 16256 128 = true := by decide +kernel
theorem price12288_12544 : segment 12288 256 = true := join_segments (i := 12288) (a := 128) (b := 128) price12288_12416 price12416_12544
theorem price12544_12800 : segment 12544 256 = true := join_segments (i := 12544) (a := 128) (b := 128) price12544_12672 price12672_12800
theorem price12800_13056 : segment 12800 256 = true := join_segments (i := 12800) (a := 128) (b := 128) price12800_12928 price12928_13056
theorem price13056_13312 : segment 13056 256 = true := join_segments (i := 13056) (a := 128) (b := 128) price13056_13184 price13184_13312
theorem price13312_13568 : segment 13312 256 = true := join_segments (i := 13312) (a := 128) (b := 128) price13312_13440 price13440_13568
theorem price13568_13824 : segment 13568 256 = true := join_segments (i := 13568) (a := 128) (b := 128) price13568_13696 price13696_13824
theorem price13824_14080 : segment 13824 256 = true := join_segments (i := 13824) (a := 128) (b := 128) price13824_13952 price13952_14080
theorem price14080_14336 : segment 14080 256 = true := join_segments (i := 14080) (a := 128) (b := 128) price14080_14208 price14208_14336
theorem price14336_14592 : segment 14336 256 = true := join_segments (i := 14336) (a := 128) (b := 128) price14336_14464 price14464_14592
theorem price14592_14848 : segment 14592 256 = true := join_segments (i := 14592) (a := 128) (b := 128) price14592_14720 price14720_14848
theorem price14848_15104 : segment 14848 256 = true := join_segments (i := 14848) (a := 128) (b := 128) price14848_14976 price14976_15104
theorem price15104_15360 : segment 15104 256 = true := join_segments (i := 15104) (a := 128) (b := 128) price15104_15232 price15232_15360
theorem price15360_15616 : segment 15360 256 = true := join_segments (i := 15360) (a := 128) (b := 128) price15360_15488 price15488_15616
theorem price15616_15872 : segment 15616 256 = true := join_segments (i := 15616) (a := 128) (b := 128) price15616_15744 price15744_15872
theorem price15872_16128 : segment 15872 256 = true := join_segments (i := 15872) (a := 128) (b := 128) price15872_16000 price16000_16128
theorem price16128_16384 : segment 16128 256 = true := join_segments (i := 16128) (a := 128) (b := 128) price16128_16256 price16256_16384
theorem price12288_12800 : segment 12288 512 = true := join_segments (i := 12288) (a := 256) (b := 256) price12288_12544 price12544_12800
theorem price12800_13312 : segment 12800 512 = true := join_segments (i := 12800) (a := 256) (b := 256) price12800_13056 price13056_13312
theorem price13312_13824 : segment 13312 512 = true := join_segments (i := 13312) (a := 256) (b := 256) price13312_13568 price13568_13824
theorem price13824_14336 : segment 13824 512 = true := join_segments (i := 13824) (a := 256) (b := 256) price13824_14080 price14080_14336
theorem price14336_14848 : segment 14336 512 = true := join_segments (i := 14336) (a := 256) (b := 256) price14336_14592 price14592_14848
theorem price14848_15360 : segment 14848 512 = true := join_segments (i := 14848) (a := 256) (b := 256) price14848_15104 price15104_15360
theorem price15360_15872 : segment 15360 512 = true := join_segments (i := 15360) (a := 256) (b := 256) price15360_15616 price15616_15872
theorem price15872_16384 : segment 15872 512 = true := join_segments (i := 15872) (a := 256) (b := 256) price15872_16128 price16128_16384
theorem price12288_13312 : segment 12288 1024 = true := join_segments (i := 12288) (a := 512) (b := 512) price12288_12800 price12800_13312
theorem price13312_14336 : segment 13312 1024 = true := join_segments (i := 13312) (a := 512) (b := 512) price13312_13824 price13824_14336
theorem price14336_15360 : segment 14336 1024 = true := join_segments (i := 14336) (a := 512) (b := 512) price14336_14848 price14848_15360
theorem price15360_16384 : segment 15360 1024 = true := join_segments (i := 15360) (a := 512) (b := 512) price15360_15872 price15872_16384
theorem price12288_14336 : segment 12288 2048 = true := join_segments (i := 12288) (a := 1024) (b := 1024) price12288_13312 price13312_14336
theorem price14336_16384 : segment 14336 2048 = true := join_segments (i := 14336) (a := 1024) (b := 1024) price14336_15360 price15360_16384
theorem price12288_16384 : segment 12288 4096 = true := join_segments (i := 12288) (a := 2048) (b := 2048) price12288_14336 price14336_16384
end T22.Price.Dispatch
