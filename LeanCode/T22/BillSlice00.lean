import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price0_128 : segment 0 128 = true := by decide +kernel
theorem price128_256 : segment 128 128 = true := by decide +kernel
theorem price256_384 : segment 256 128 = true := by decide +kernel
theorem price384_512 : segment 384 128 = true := by decide +kernel
theorem price512_640 : segment 512 128 = true := by decide +kernel
theorem price640_768 : segment 640 128 = true := by decide +kernel
theorem price768_896 : segment 768 128 = true := by decide +kernel
theorem price896_1024 : segment 896 128 = true := by decide +kernel
theorem price1024_1152 : segment 1024 128 = true := by decide +kernel
theorem price1152_1280 : segment 1152 128 = true := by decide +kernel
theorem price1280_1408 : segment 1280 128 = true := by decide +kernel
theorem price1408_1536 : segment 1408 128 = true := by decide +kernel
theorem price1536_1664 : segment 1536 128 = true := by decide +kernel
theorem price1664_1792 : segment 1664 128 = true := by decide +kernel
theorem price1792_1920 : segment 1792 128 = true := by decide +kernel
theorem price1920_2048 : segment 1920 128 = true := by decide +kernel
theorem price2048_2176 : segment 2048 128 = true := by decide +kernel
theorem price2176_2304 : segment 2176 128 = true := by decide +kernel
theorem price2304_2432 : segment 2304 128 = true := by decide +kernel
theorem price2432_2560 : segment 2432 128 = true := by decide +kernel
theorem price2560_2688 : segment 2560 128 = true := by decide +kernel
theorem price2688_2816 : segment 2688 128 = true := by decide +kernel
theorem price2816_2944 : segment 2816 128 = true := by decide +kernel
theorem price2944_3072 : segment 2944 128 = true := by decide +kernel
theorem price3072_3200 : segment 3072 128 = true := by decide +kernel
theorem price3200_3328 : segment 3200 128 = true := by decide +kernel
theorem price3328_3456 : segment 3328 128 = true := by decide +kernel
theorem price3456_3584 : segment 3456 128 = true := by decide +kernel
theorem price3584_3712 : segment 3584 128 = true := by decide +kernel
theorem price3712_3840 : segment 3712 128 = true := by decide +kernel
theorem price3840_3968 : segment 3840 128 = true := by decide +kernel
theorem price3968_4096 : segment 3968 128 = true := by decide +kernel
theorem price0_256 : segment 0 256 = true := join_segments (i := 0) (a := 128) (b := 128) price0_128 price128_256
theorem price256_512 : segment 256 256 = true := join_segments (i := 256) (a := 128) (b := 128) price256_384 price384_512
theorem price512_768 : segment 512 256 = true := join_segments (i := 512) (a := 128) (b := 128) price512_640 price640_768
theorem price768_1024 : segment 768 256 = true := join_segments (i := 768) (a := 128) (b := 128) price768_896 price896_1024
theorem price1024_1280 : segment 1024 256 = true := join_segments (i := 1024) (a := 128) (b := 128) price1024_1152 price1152_1280
theorem price1280_1536 : segment 1280 256 = true := join_segments (i := 1280) (a := 128) (b := 128) price1280_1408 price1408_1536
theorem price1536_1792 : segment 1536 256 = true := join_segments (i := 1536) (a := 128) (b := 128) price1536_1664 price1664_1792
theorem price1792_2048 : segment 1792 256 = true := join_segments (i := 1792) (a := 128) (b := 128) price1792_1920 price1920_2048
theorem price2048_2304 : segment 2048 256 = true := join_segments (i := 2048) (a := 128) (b := 128) price2048_2176 price2176_2304
theorem price2304_2560 : segment 2304 256 = true := join_segments (i := 2304) (a := 128) (b := 128) price2304_2432 price2432_2560
theorem price2560_2816 : segment 2560 256 = true := join_segments (i := 2560) (a := 128) (b := 128) price2560_2688 price2688_2816
theorem price2816_3072 : segment 2816 256 = true := join_segments (i := 2816) (a := 128) (b := 128) price2816_2944 price2944_3072
theorem price3072_3328 : segment 3072 256 = true := join_segments (i := 3072) (a := 128) (b := 128) price3072_3200 price3200_3328
theorem price3328_3584 : segment 3328 256 = true := join_segments (i := 3328) (a := 128) (b := 128) price3328_3456 price3456_3584
theorem price3584_3840 : segment 3584 256 = true := join_segments (i := 3584) (a := 128) (b := 128) price3584_3712 price3712_3840
theorem price3840_4096 : segment 3840 256 = true := join_segments (i := 3840) (a := 128) (b := 128) price3840_3968 price3968_4096
theorem price0_512 : segment 0 512 = true := join_segments (i := 0) (a := 256) (b := 256) price0_256 price256_512
theorem price512_1024 : segment 512 512 = true := join_segments (i := 512) (a := 256) (b := 256) price512_768 price768_1024
theorem price1024_1536 : segment 1024 512 = true := join_segments (i := 1024) (a := 256) (b := 256) price1024_1280 price1280_1536
theorem price1536_2048 : segment 1536 512 = true := join_segments (i := 1536) (a := 256) (b := 256) price1536_1792 price1792_2048
theorem price2048_2560 : segment 2048 512 = true := join_segments (i := 2048) (a := 256) (b := 256) price2048_2304 price2304_2560
theorem price2560_3072 : segment 2560 512 = true := join_segments (i := 2560) (a := 256) (b := 256) price2560_2816 price2816_3072
theorem price3072_3584 : segment 3072 512 = true := join_segments (i := 3072) (a := 256) (b := 256) price3072_3328 price3328_3584
theorem price3584_4096 : segment 3584 512 = true := join_segments (i := 3584) (a := 256) (b := 256) price3584_3840 price3840_4096
theorem price0_1024 : segment 0 1024 = true := join_segments (i := 0) (a := 512) (b := 512) price0_512 price512_1024
theorem price1024_2048 : segment 1024 1024 = true := join_segments (i := 1024) (a := 512) (b := 512) price1024_1536 price1536_2048
theorem price2048_3072 : segment 2048 1024 = true := join_segments (i := 2048) (a := 512) (b := 512) price2048_2560 price2560_3072
theorem price3072_4096 : segment 3072 1024 = true := join_segments (i := 3072) (a := 512) (b := 512) price3072_3584 price3584_4096
theorem price0_2048 : segment 0 2048 = true := join_segments (i := 0) (a := 1024) (b := 1024) price0_1024 price1024_2048
theorem price2048_4096 : segment 2048 2048 = true := join_segments (i := 2048) (a := 1024) (b := 1024) price2048_3072 price3072_4096
theorem price0_4096 : segment 0 4096 = true := join_segments (i := 0) (a := 2048) (b := 2048) price0_2048 price2048_4096
end T22.Price.Dispatch
