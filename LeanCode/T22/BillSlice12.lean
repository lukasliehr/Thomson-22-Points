import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price49152_49280 : segment 49152 128 = true := by decide +kernel
theorem price49280_49408 : segment 49280 128 = true := by decide +kernel
theorem price49408_49536 : segment 49408 128 = true := by decide +kernel
theorem price49536_49664 : segment 49536 128 = true := by decide +kernel
theorem price49664_49792 : segment 49664 128 = true := by decide +kernel
theorem price49792_49920 : segment 49792 128 = true := by decide +kernel
theorem price49920_50048 : segment 49920 128 = true := by decide +kernel
theorem price50048_50176 : segment 50048 128 = true := by decide +kernel
theorem price50176_50304 : segment 50176 128 = true := by decide +kernel
theorem price50304_50432 : segment 50304 128 = true := by decide +kernel
theorem price50432_50560 : segment 50432 128 = true := by decide +kernel
theorem price50560_50688 : segment 50560 128 = true := by decide +kernel
theorem price50688_50816 : segment 50688 128 = true := by decide +kernel
theorem price50816_50944 : segment 50816 128 = true := by decide +kernel
theorem price50944_51072 : segment 50944 128 = true := by decide +kernel
theorem price51072_51200 : segment 51072 128 = true := by decide +kernel
theorem price51200_51328 : segment 51200 128 = true := by decide +kernel
theorem price51328_51456 : segment 51328 128 = true := by decide +kernel
theorem price51456_51584 : segment 51456 128 = true := by decide +kernel
theorem price51584_51712 : segment 51584 128 = true := by decide +kernel
theorem price51712_51840 : segment 51712 128 = true := by decide +kernel
theorem price51840_51968 : segment 51840 128 = true := by decide +kernel
theorem price51968_52096 : segment 51968 128 = true := by decide +kernel
theorem price52096_52224 : segment 52096 128 = true := by decide +kernel
theorem price52224_52352 : segment 52224 128 = true := by decide +kernel
theorem price52352_52480 : segment 52352 128 = true := by decide +kernel
theorem price52480_52608 : segment 52480 128 = true := by decide +kernel
theorem price52608_52736 : segment 52608 128 = true := by decide +kernel
theorem price52736_52864 : segment 52736 128 = true := by decide +kernel
theorem price52864_52992 : segment 52864 128 = true := by decide +kernel
theorem price52992_53120 : segment 52992 128 = true := by decide +kernel
theorem price53120_53248 : segment 53120 128 = true := by decide +kernel
theorem price49152_49408 : segment 49152 256 = true := join_segments (i := 49152) (a := 128) (b := 128) price49152_49280 price49280_49408
theorem price49408_49664 : segment 49408 256 = true := join_segments (i := 49408) (a := 128) (b := 128) price49408_49536 price49536_49664
theorem price49664_49920 : segment 49664 256 = true := join_segments (i := 49664) (a := 128) (b := 128) price49664_49792 price49792_49920
theorem price49920_50176 : segment 49920 256 = true := join_segments (i := 49920) (a := 128) (b := 128) price49920_50048 price50048_50176
theorem price50176_50432 : segment 50176 256 = true := join_segments (i := 50176) (a := 128) (b := 128) price50176_50304 price50304_50432
theorem price50432_50688 : segment 50432 256 = true := join_segments (i := 50432) (a := 128) (b := 128) price50432_50560 price50560_50688
theorem price50688_50944 : segment 50688 256 = true := join_segments (i := 50688) (a := 128) (b := 128) price50688_50816 price50816_50944
theorem price50944_51200 : segment 50944 256 = true := join_segments (i := 50944) (a := 128) (b := 128) price50944_51072 price51072_51200
theorem price51200_51456 : segment 51200 256 = true := join_segments (i := 51200) (a := 128) (b := 128) price51200_51328 price51328_51456
theorem price51456_51712 : segment 51456 256 = true := join_segments (i := 51456) (a := 128) (b := 128) price51456_51584 price51584_51712
theorem price51712_51968 : segment 51712 256 = true := join_segments (i := 51712) (a := 128) (b := 128) price51712_51840 price51840_51968
theorem price51968_52224 : segment 51968 256 = true := join_segments (i := 51968) (a := 128) (b := 128) price51968_52096 price52096_52224
theorem price52224_52480 : segment 52224 256 = true := join_segments (i := 52224) (a := 128) (b := 128) price52224_52352 price52352_52480
theorem price52480_52736 : segment 52480 256 = true := join_segments (i := 52480) (a := 128) (b := 128) price52480_52608 price52608_52736
theorem price52736_52992 : segment 52736 256 = true := join_segments (i := 52736) (a := 128) (b := 128) price52736_52864 price52864_52992
theorem price52992_53248 : segment 52992 256 = true := join_segments (i := 52992) (a := 128) (b := 128) price52992_53120 price53120_53248
theorem price49152_49664 : segment 49152 512 = true := join_segments (i := 49152) (a := 256) (b := 256) price49152_49408 price49408_49664
theorem price49664_50176 : segment 49664 512 = true := join_segments (i := 49664) (a := 256) (b := 256) price49664_49920 price49920_50176
theorem price50176_50688 : segment 50176 512 = true := join_segments (i := 50176) (a := 256) (b := 256) price50176_50432 price50432_50688
theorem price50688_51200 : segment 50688 512 = true := join_segments (i := 50688) (a := 256) (b := 256) price50688_50944 price50944_51200
theorem price51200_51712 : segment 51200 512 = true := join_segments (i := 51200) (a := 256) (b := 256) price51200_51456 price51456_51712
theorem price51712_52224 : segment 51712 512 = true := join_segments (i := 51712) (a := 256) (b := 256) price51712_51968 price51968_52224
theorem price52224_52736 : segment 52224 512 = true := join_segments (i := 52224) (a := 256) (b := 256) price52224_52480 price52480_52736
theorem price52736_53248 : segment 52736 512 = true := join_segments (i := 52736) (a := 256) (b := 256) price52736_52992 price52992_53248
theorem price49152_50176 : segment 49152 1024 = true := join_segments (i := 49152) (a := 512) (b := 512) price49152_49664 price49664_50176
theorem price50176_51200 : segment 50176 1024 = true := join_segments (i := 50176) (a := 512) (b := 512) price50176_50688 price50688_51200
theorem price51200_52224 : segment 51200 1024 = true := join_segments (i := 51200) (a := 512) (b := 512) price51200_51712 price51712_52224
theorem price52224_53248 : segment 52224 1024 = true := join_segments (i := 52224) (a := 512) (b := 512) price52224_52736 price52736_53248
theorem price49152_51200 : segment 49152 2048 = true := join_segments (i := 49152) (a := 1024) (b := 1024) price49152_50176 price50176_51200
theorem price51200_53248 : segment 51200 2048 = true := join_segments (i := 51200) (a := 1024) (b := 1024) price51200_52224 price52224_53248
theorem price49152_53248 : segment 49152 4096 = true := join_segments (i := 49152) (a := 2048) (b := 2048) price49152_51200 price51200_53248
end T22.Price.Dispatch
