import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price16384_16512 : segment 16384 128 = true := by decide +kernel
theorem price16512_16640 : segment 16512 128 = true := by decide +kernel
theorem price16640_16768 : segment 16640 128 = true := by decide +kernel
theorem price16768_16896 : segment 16768 128 = true := by decide +kernel
theorem price16896_17024 : segment 16896 128 = true := by decide +kernel
theorem price17024_17152 : segment 17024 128 = true := by decide +kernel
theorem price17152_17280 : segment 17152 128 = true := by decide +kernel
theorem price17280_17408 : segment 17280 128 = true := by decide +kernel
theorem price17408_17536 : segment 17408 128 = true := by decide +kernel
theorem price17536_17664 : segment 17536 128 = true := by decide +kernel
theorem price17664_17792 : segment 17664 128 = true := by decide +kernel
theorem price17792_17920 : segment 17792 128 = true := by decide +kernel
theorem price17920_18048 : segment 17920 128 = true := by decide +kernel
theorem price18048_18176 : segment 18048 128 = true := by decide +kernel
theorem price18176_18304 : segment 18176 128 = true := by decide +kernel
theorem price18304_18432 : segment 18304 128 = true := by decide +kernel
theorem price18432_18560 : segment 18432 128 = true := by decide +kernel
theorem price18560_18688 : segment 18560 128 = true := by decide +kernel
theorem price18688_18816 : segment 18688 128 = true := by decide +kernel
theorem price18816_18944 : segment 18816 128 = true := by decide +kernel
theorem price18944_19072 : segment 18944 128 = true := by decide +kernel
theorem price19072_19200 : segment 19072 128 = true := by decide +kernel
theorem price19200_19328 : segment 19200 128 = true := by decide +kernel
theorem price19328_19456 : segment 19328 128 = true := by decide +kernel
theorem price19456_19584 : segment 19456 128 = true := by decide +kernel
theorem price19584_19712 : segment 19584 128 = true := by decide +kernel
theorem price19712_19840 : segment 19712 128 = true := by decide +kernel
theorem price19840_19968 : segment 19840 128 = true := by decide +kernel
theorem price19968_20096 : segment 19968 128 = true := by decide +kernel
theorem price20096_20224 : segment 20096 128 = true := by decide +kernel
theorem price20224_20352 : segment 20224 128 = true := by decide +kernel
theorem price20352_20480 : segment 20352 128 = true := by decide +kernel
theorem price16384_16640 : segment 16384 256 = true := join_segments (i := 16384) (a := 128) (b := 128) price16384_16512 price16512_16640
theorem price16640_16896 : segment 16640 256 = true := join_segments (i := 16640) (a := 128) (b := 128) price16640_16768 price16768_16896
theorem price16896_17152 : segment 16896 256 = true := join_segments (i := 16896) (a := 128) (b := 128) price16896_17024 price17024_17152
theorem price17152_17408 : segment 17152 256 = true := join_segments (i := 17152) (a := 128) (b := 128) price17152_17280 price17280_17408
theorem price17408_17664 : segment 17408 256 = true := join_segments (i := 17408) (a := 128) (b := 128) price17408_17536 price17536_17664
theorem price17664_17920 : segment 17664 256 = true := join_segments (i := 17664) (a := 128) (b := 128) price17664_17792 price17792_17920
theorem price17920_18176 : segment 17920 256 = true := join_segments (i := 17920) (a := 128) (b := 128) price17920_18048 price18048_18176
theorem price18176_18432 : segment 18176 256 = true := join_segments (i := 18176) (a := 128) (b := 128) price18176_18304 price18304_18432
theorem price18432_18688 : segment 18432 256 = true := join_segments (i := 18432) (a := 128) (b := 128) price18432_18560 price18560_18688
theorem price18688_18944 : segment 18688 256 = true := join_segments (i := 18688) (a := 128) (b := 128) price18688_18816 price18816_18944
theorem price18944_19200 : segment 18944 256 = true := join_segments (i := 18944) (a := 128) (b := 128) price18944_19072 price19072_19200
theorem price19200_19456 : segment 19200 256 = true := join_segments (i := 19200) (a := 128) (b := 128) price19200_19328 price19328_19456
theorem price19456_19712 : segment 19456 256 = true := join_segments (i := 19456) (a := 128) (b := 128) price19456_19584 price19584_19712
theorem price19712_19968 : segment 19712 256 = true := join_segments (i := 19712) (a := 128) (b := 128) price19712_19840 price19840_19968
theorem price19968_20224 : segment 19968 256 = true := join_segments (i := 19968) (a := 128) (b := 128) price19968_20096 price20096_20224
theorem price20224_20480 : segment 20224 256 = true := join_segments (i := 20224) (a := 128) (b := 128) price20224_20352 price20352_20480
theorem price16384_16896 : segment 16384 512 = true := join_segments (i := 16384) (a := 256) (b := 256) price16384_16640 price16640_16896
theorem price16896_17408 : segment 16896 512 = true := join_segments (i := 16896) (a := 256) (b := 256) price16896_17152 price17152_17408
theorem price17408_17920 : segment 17408 512 = true := join_segments (i := 17408) (a := 256) (b := 256) price17408_17664 price17664_17920
theorem price17920_18432 : segment 17920 512 = true := join_segments (i := 17920) (a := 256) (b := 256) price17920_18176 price18176_18432
theorem price18432_18944 : segment 18432 512 = true := join_segments (i := 18432) (a := 256) (b := 256) price18432_18688 price18688_18944
theorem price18944_19456 : segment 18944 512 = true := join_segments (i := 18944) (a := 256) (b := 256) price18944_19200 price19200_19456
theorem price19456_19968 : segment 19456 512 = true := join_segments (i := 19456) (a := 256) (b := 256) price19456_19712 price19712_19968
theorem price19968_20480 : segment 19968 512 = true := join_segments (i := 19968) (a := 256) (b := 256) price19968_20224 price20224_20480
theorem price16384_17408 : segment 16384 1024 = true := join_segments (i := 16384) (a := 512) (b := 512) price16384_16896 price16896_17408
theorem price17408_18432 : segment 17408 1024 = true := join_segments (i := 17408) (a := 512) (b := 512) price17408_17920 price17920_18432
theorem price18432_19456 : segment 18432 1024 = true := join_segments (i := 18432) (a := 512) (b := 512) price18432_18944 price18944_19456
theorem price19456_20480 : segment 19456 1024 = true := join_segments (i := 19456) (a := 512) (b := 512) price19456_19968 price19968_20480
theorem price16384_18432 : segment 16384 2048 = true := join_segments (i := 16384) (a := 1024) (b := 1024) price16384_17408 price17408_18432
theorem price18432_20480 : segment 18432 2048 = true := join_segments (i := 18432) (a := 1024) (b := 1024) price18432_19456 price19456_20480
theorem price16384_20480 : segment 16384 4096 = true := join_segments (i := 16384) (a := 2048) (b := 2048) price16384_18432 price18432_20480
end T22.Price.Dispatch
