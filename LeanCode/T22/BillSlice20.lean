import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price81920_82048 : segment 81920 128 = true := by decide +kernel
theorem price82048_82176 : segment 82048 128 = true := by decide +kernel
theorem price82176_82304 : segment 82176 128 = true := by decide +kernel
theorem price82304_82432 : segment 82304 128 = true := by decide +kernel
theorem price82432_82560 : segment 82432 128 = true := by decide +kernel
theorem price82560_82688 : segment 82560 128 = true := by decide +kernel
theorem price82688_82816 : segment 82688 128 = true := by decide +kernel
theorem price82816_82944 : segment 82816 128 = true := by decide +kernel
theorem price82944_83072 : segment 82944 128 = true := by decide +kernel
theorem price83072_83200 : segment 83072 128 = true := by decide +kernel
theorem price83200_83328 : segment 83200 128 = true := by decide +kernel
theorem price83328_83456 : segment 83328 128 = true := by decide +kernel
theorem price83456_83584 : segment 83456 128 = true := by decide +kernel
theorem price83584_83712 : segment 83584 128 = true := by decide +kernel
theorem price83712_83840 : segment 83712 128 = true := by decide +kernel
theorem price83840_83968 : segment 83840 128 = true := by decide +kernel
theorem price83968_84096 : segment 83968 128 = true := by decide +kernel
theorem price84096_84224 : segment 84096 128 = true := by decide +kernel
theorem price84224_84352 : segment 84224 128 = true := by decide +kernel
theorem price84352_84480 : segment 84352 128 = true := by decide +kernel
theorem price84480_84608 : segment 84480 128 = true := by decide +kernel
theorem price84608_84736 : segment 84608 128 = true := by decide +kernel
theorem price84736_84864 : segment 84736 128 = true := by decide +kernel
theorem price84864_84992 : segment 84864 128 = true := by decide +kernel
theorem price84992_85120 : segment 84992 128 = true := by decide +kernel
theorem price85120_85248 : segment 85120 128 = true := by decide +kernel
theorem price85248_85376 : segment 85248 128 = true := by decide +kernel
theorem price85376_85504 : segment 85376 128 = true := by decide +kernel
theorem price85504_85632 : segment 85504 128 = true := by decide +kernel
theorem price85632_85760 : segment 85632 128 = true := by decide +kernel
theorem price85760_85888 : segment 85760 128 = true := by decide +kernel
theorem price85888_86016 : segment 85888 128 = true := by decide +kernel
theorem price81920_82176 : segment 81920 256 = true := join_segments (i := 81920) (a := 128) (b := 128) price81920_82048 price82048_82176
theorem price82176_82432 : segment 82176 256 = true := join_segments (i := 82176) (a := 128) (b := 128) price82176_82304 price82304_82432
theorem price82432_82688 : segment 82432 256 = true := join_segments (i := 82432) (a := 128) (b := 128) price82432_82560 price82560_82688
theorem price82688_82944 : segment 82688 256 = true := join_segments (i := 82688) (a := 128) (b := 128) price82688_82816 price82816_82944
theorem price82944_83200 : segment 82944 256 = true := join_segments (i := 82944) (a := 128) (b := 128) price82944_83072 price83072_83200
theorem price83200_83456 : segment 83200 256 = true := join_segments (i := 83200) (a := 128) (b := 128) price83200_83328 price83328_83456
theorem price83456_83712 : segment 83456 256 = true := join_segments (i := 83456) (a := 128) (b := 128) price83456_83584 price83584_83712
theorem price83712_83968 : segment 83712 256 = true := join_segments (i := 83712) (a := 128) (b := 128) price83712_83840 price83840_83968
theorem price83968_84224 : segment 83968 256 = true := join_segments (i := 83968) (a := 128) (b := 128) price83968_84096 price84096_84224
theorem price84224_84480 : segment 84224 256 = true := join_segments (i := 84224) (a := 128) (b := 128) price84224_84352 price84352_84480
theorem price84480_84736 : segment 84480 256 = true := join_segments (i := 84480) (a := 128) (b := 128) price84480_84608 price84608_84736
theorem price84736_84992 : segment 84736 256 = true := join_segments (i := 84736) (a := 128) (b := 128) price84736_84864 price84864_84992
theorem price84992_85248 : segment 84992 256 = true := join_segments (i := 84992) (a := 128) (b := 128) price84992_85120 price85120_85248
theorem price85248_85504 : segment 85248 256 = true := join_segments (i := 85248) (a := 128) (b := 128) price85248_85376 price85376_85504
theorem price85504_85760 : segment 85504 256 = true := join_segments (i := 85504) (a := 128) (b := 128) price85504_85632 price85632_85760
theorem price85760_86016 : segment 85760 256 = true := join_segments (i := 85760) (a := 128) (b := 128) price85760_85888 price85888_86016
theorem price81920_82432 : segment 81920 512 = true := join_segments (i := 81920) (a := 256) (b := 256) price81920_82176 price82176_82432
theorem price82432_82944 : segment 82432 512 = true := join_segments (i := 82432) (a := 256) (b := 256) price82432_82688 price82688_82944
theorem price82944_83456 : segment 82944 512 = true := join_segments (i := 82944) (a := 256) (b := 256) price82944_83200 price83200_83456
theorem price83456_83968 : segment 83456 512 = true := join_segments (i := 83456) (a := 256) (b := 256) price83456_83712 price83712_83968
theorem price83968_84480 : segment 83968 512 = true := join_segments (i := 83968) (a := 256) (b := 256) price83968_84224 price84224_84480
theorem price84480_84992 : segment 84480 512 = true := join_segments (i := 84480) (a := 256) (b := 256) price84480_84736 price84736_84992
theorem price84992_85504 : segment 84992 512 = true := join_segments (i := 84992) (a := 256) (b := 256) price84992_85248 price85248_85504
theorem price85504_86016 : segment 85504 512 = true := join_segments (i := 85504) (a := 256) (b := 256) price85504_85760 price85760_86016
theorem price81920_82944 : segment 81920 1024 = true := join_segments (i := 81920) (a := 512) (b := 512) price81920_82432 price82432_82944
theorem price82944_83968 : segment 82944 1024 = true := join_segments (i := 82944) (a := 512) (b := 512) price82944_83456 price83456_83968
theorem price83968_84992 : segment 83968 1024 = true := join_segments (i := 83968) (a := 512) (b := 512) price83968_84480 price84480_84992
theorem price84992_86016 : segment 84992 1024 = true := join_segments (i := 84992) (a := 512) (b := 512) price84992_85504 price85504_86016
theorem price81920_83968 : segment 81920 2048 = true := join_segments (i := 81920) (a := 1024) (b := 1024) price81920_82944 price82944_83968
theorem price83968_86016 : segment 83968 2048 = true := join_segments (i := 83968) (a := 1024) (b := 1024) price83968_84992 price84992_86016
theorem price81920_86016 : segment 81920 4096 = true := join_segments (i := 81920) (a := 2048) (b := 2048) price81920_83968 price83968_86016
end T22.Price.Dispatch
