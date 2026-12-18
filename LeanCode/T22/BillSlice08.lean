import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price32768_32896 : segment 32768 128 = true := by decide +kernel
theorem price32896_33024 : segment 32896 128 = true := by decide +kernel
theorem price33024_33152 : segment 33024 128 = true := by decide +kernel
theorem price33152_33280 : segment 33152 128 = true := by decide +kernel
theorem price33280_33408 : segment 33280 128 = true := by decide +kernel
theorem price33408_33536 : segment 33408 128 = true := by decide +kernel
theorem price33536_33664 : segment 33536 128 = true := by decide +kernel
theorem price33664_33792 : segment 33664 128 = true := by decide +kernel
theorem price33792_33920 : segment 33792 128 = true := by decide +kernel
theorem price33920_34048 : segment 33920 128 = true := by decide +kernel
theorem price34048_34176 : segment 34048 128 = true := by decide +kernel
theorem price34176_34304 : segment 34176 128 = true := by decide +kernel
theorem price34304_34432 : segment 34304 128 = true := by decide +kernel
theorem price34432_34560 : segment 34432 128 = true := by decide +kernel
theorem price34560_34688 : segment 34560 128 = true := by decide +kernel
theorem price34688_34816 : segment 34688 128 = true := by decide +kernel
theorem price34816_34944 : segment 34816 128 = true := by decide +kernel
theorem price34944_35072 : segment 34944 128 = true := by decide +kernel
theorem price35072_35200 : segment 35072 128 = true := by decide +kernel
theorem price35200_35328 : segment 35200 128 = true := by decide +kernel
theorem price35328_35456 : segment 35328 128 = true := by decide +kernel
theorem price35456_35584 : segment 35456 128 = true := by decide +kernel
theorem price35584_35712 : segment 35584 128 = true := by decide +kernel
theorem price35712_35840 : segment 35712 128 = true := by decide +kernel
theorem price35840_35968 : segment 35840 128 = true := by decide +kernel
theorem price35968_36096 : segment 35968 128 = true := by decide +kernel
theorem price36096_36224 : segment 36096 128 = true := by decide +kernel
theorem price36224_36352 : segment 36224 128 = true := by decide +kernel
theorem price36352_36480 : segment 36352 128 = true := by decide +kernel
theorem price36480_36608 : segment 36480 128 = true := by decide +kernel
theorem price36608_36736 : segment 36608 128 = true := by decide +kernel
theorem price36736_36864 : segment 36736 128 = true := by decide +kernel
theorem price32768_33024 : segment 32768 256 = true := join_segments (i := 32768) (a := 128) (b := 128) price32768_32896 price32896_33024
theorem price33024_33280 : segment 33024 256 = true := join_segments (i := 33024) (a := 128) (b := 128) price33024_33152 price33152_33280
theorem price33280_33536 : segment 33280 256 = true := join_segments (i := 33280) (a := 128) (b := 128) price33280_33408 price33408_33536
theorem price33536_33792 : segment 33536 256 = true := join_segments (i := 33536) (a := 128) (b := 128) price33536_33664 price33664_33792
theorem price33792_34048 : segment 33792 256 = true := join_segments (i := 33792) (a := 128) (b := 128) price33792_33920 price33920_34048
theorem price34048_34304 : segment 34048 256 = true := join_segments (i := 34048) (a := 128) (b := 128) price34048_34176 price34176_34304
theorem price34304_34560 : segment 34304 256 = true := join_segments (i := 34304) (a := 128) (b := 128) price34304_34432 price34432_34560
theorem price34560_34816 : segment 34560 256 = true := join_segments (i := 34560) (a := 128) (b := 128) price34560_34688 price34688_34816
theorem price34816_35072 : segment 34816 256 = true := join_segments (i := 34816) (a := 128) (b := 128) price34816_34944 price34944_35072
theorem price35072_35328 : segment 35072 256 = true := join_segments (i := 35072) (a := 128) (b := 128) price35072_35200 price35200_35328
theorem price35328_35584 : segment 35328 256 = true := join_segments (i := 35328) (a := 128) (b := 128) price35328_35456 price35456_35584
theorem price35584_35840 : segment 35584 256 = true := join_segments (i := 35584) (a := 128) (b := 128) price35584_35712 price35712_35840
theorem price35840_36096 : segment 35840 256 = true := join_segments (i := 35840) (a := 128) (b := 128) price35840_35968 price35968_36096
theorem price36096_36352 : segment 36096 256 = true := join_segments (i := 36096) (a := 128) (b := 128) price36096_36224 price36224_36352
theorem price36352_36608 : segment 36352 256 = true := join_segments (i := 36352) (a := 128) (b := 128) price36352_36480 price36480_36608
theorem price36608_36864 : segment 36608 256 = true := join_segments (i := 36608) (a := 128) (b := 128) price36608_36736 price36736_36864
theorem price32768_33280 : segment 32768 512 = true := join_segments (i := 32768) (a := 256) (b := 256) price32768_33024 price33024_33280
theorem price33280_33792 : segment 33280 512 = true := join_segments (i := 33280) (a := 256) (b := 256) price33280_33536 price33536_33792
theorem price33792_34304 : segment 33792 512 = true := join_segments (i := 33792) (a := 256) (b := 256) price33792_34048 price34048_34304
theorem price34304_34816 : segment 34304 512 = true := join_segments (i := 34304) (a := 256) (b := 256) price34304_34560 price34560_34816
theorem price34816_35328 : segment 34816 512 = true := join_segments (i := 34816) (a := 256) (b := 256) price34816_35072 price35072_35328
theorem price35328_35840 : segment 35328 512 = true := join_segments (i := 35328) (a := 256) (b := 256) price35328_35584 price35584_35840
theorem price35840_36352 : segment 35840 512 = true := join_segments (i := 35840) (a := 256) (b := 256) price35840_36096 price36096_36352
theorem price36352_36864 : segment 36352 512 = true := join_segments (i := 36352) (a := 256) (b := 256) price36352_36608 price36608_36864
theorem price32768_33792 : segment 32768 1024 = true := join_segments (i := 32768) (a := 512) (b := 512) price32768_33280 price33280_33792
theorem price33792_34816 : segment 33792 1024 = true := join_segments (i := 33792) (a := 512) (b := 512) price33792_34304 price34304_34816
theorem price34816_35840 : segment 34816 1024 = true := join_segments (i := 34816) (a := 512) (b := 512) price34816_35328 price35328_35840
theorem price35840_36864 : segment 35840 1024 = true := join_segments (i := 35840) (a := 512) (b := 512) price35840_36352 price36352_36864
theorem price32768_34816 : segment 32768 2048 = true := join_segments (i := 32768) (a := 1024) (b := 1024) price32768_33792 price33792_34816
theorem price34816_36864 : segment 34816 2048 = true := join_segments (i := 34816) (a := 1024) (b := 1024) price34816_35840 price35840_36864
theorem price32768_36864 : segment 32768 4096 = true := join_segments (i := 32768) (a := 2048) (b := 2048) price32768_34816 price34816_36864
end T22.Price.Dispatch
