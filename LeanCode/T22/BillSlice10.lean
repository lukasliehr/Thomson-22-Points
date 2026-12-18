import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price40960_41088 : segment 40960 128 = true := by decide +kernel
theorem price41088_41216 : segment 41088 128 = true := by decide +kernel
theorem price41216_41344 : segment 41216 128 = true := by decide +kernel
theorem price41344_41472 : segment 41344 128 = true := by decide +kernel
theorem price41472_41600 : segment 41472 128 = true := by decide +kernel
theorem price41600_41728 : segment 41600 128 = true := by decide +kernel
theorem price41728_41856 : segment 41728 128 = true := by decide +kernel
theorem price41856_41984 : segment 41856 128 = true := by decide +kernel
theorem price41984_42112 : segment 41984 128 = true := by decide +kernel
theorem price42112_42240 : segment 42112 128 = true := by decide +kernel
theorem price42240_42368 : segment 42240 128 = true := by decide +kernel
theorem price42368_42496 : segment 42368 128 = true := by decide +kernel
theorem price42496_42624 : segment 42496 128 = true := by decide +kernel
theorem price42624_42752 : segment 42624 128 = true := by decide +kernel
theorem price42752_42880 : segment 42752 128 = true := by decide +kernel
theorem price42880_43008 : segment 42880 128 = true := by decide +kernel
theorem price43008_43136 : segment 43008 128 = true := by decide +kernel
theorem price43136_43264 : segment 43136 128 = true := by decide +kernel
theorem price43264_43392 : segment 43264 128 = true := by decide +kernel
theorem price43392_43520 : segment 43392 128 = true := by decide +kernel
theorem price43520_43648 : segment 43520 128 = true := by decide +kernel
theorem price43648_43776 : segment 43648 128 = true := by decide +kernel
theorem price43776_43904 : segment 43776 128 = true := by decide +kernel
theorem price43904_44032 : segment 43904 128 = true := by decide +kernel
theorem price44032_44160 : segment 44032 128 = true := by decide +kernel
theorem price44160_44288 : segment 44160 128 = true := by decide +kernel
theorem price44288_44416 : segment 44288 128 = true := by decide +kernel
theorem price44416_44544 : segment 44416 128 = true := by decide +kernel
theorem price44544_44672 : segment 44544 128 = true := by decide +kernel
theorem price44672_44800 : segment 44672 128 = true := by decide +kernel
theorem price44800_44928 : segment 44800 128 = true := by decide +kernel
theorem price44928_45056 : segment 44928 128 = true := by decide +kernel
theorem price40960_41216 : segment 40960 256 = true := join_segments (i := 40960) (a := 128) (b := 128) price40960_41088 price41088_41216
theorem price41216_41472 : segment 41216 256 = true := join_segments (i := 41216) (a := 128) (b := 128) price41216_41344 price41344_41472
theorem price41472_41728 : segment 41472 256 = true := join_segments (i := 41472) (a := 128) (b := 128) price41472_41600 price41600_41728
theorem price41728_41984 : segment 41728 256 = true := join_segments (i := 41728) (a := 128) (b := 128) price41728_41856 price41856_41984
theorem price41984_42240 : segment 41984 256 = true := join_segments (i := 41984) (a := 128) (b := 128) price41984_42112 price42112_42240
theorem price42240_42496 : segment 42240 256 = true := join_segments (i := 42240) (a := 128) (b := 128) price42240_42368 price42368_42496
theorem price42496_42752 : segment 42496 256 = true := join_segments (i := 42496) (a := 128) (b := 128) price42496_42624 price42624_42752
theorem price42752_43008 : segment 42752 256 = true := join_segments (i := 42752) (a := 128) (b := 128) price42752_42880 price42880_43008
theorem price43008_43264 : segment 43008 256 = true := join_segments (i := 43008) (a := 128) (b := 128) price43008_43136 price43136_43264
theorem price43264_43520 : segment 43264 256 = true := join_segments (i := 43264) (a := 128) (b := 128) price43264_43392 price43392_43520
theorem price43520_43776 : segment 43520 256 = true := join_segments (i := 43520) (a := 128) (b := 128) price43520_43648 price43648_43776
theorem price43776_44032 : segment 43776 256 = true := join_segments (i := 43776) (a := 128) (b := 128) price43776_43904 price43904_44032
theorem price44032_44288 : segment 44032 256 = true := join_segments (i := 44032) (a := 128) (b := 128) price44032_44160 price44160_44288
theorem price44288_44544 : segment 44288 256 = true := join_segments (i := 44288) (a := 128) (b := 128) price44288_44416 price44416_44544
theorem price44544_44800 : segment 44544 256 = true := join_segments (i := 44544) (a := 128) (b := 128) price44544_44672 price44672_44800
theorem price44800_45056 : segment 44800 256 = true := join_segments (i := 44800) (a := 128) (b := 128) price44800_44928 price44928_45056
theorem price40960_41472 : segment 40960 512 = true := join_segments (i := 40960) (a := 256) (b := 256) price40960_41216 price41216_41472
theorem price41472_41984 : segment 41472 512 = true := join_segments (i := 41472) (a := 256) (b := 256) price41472_41728 price41728_41984
theorem price41984_42496 : segment 41984 512 = true := join_segments (i := 41984) (a := 256) (b := 256) price41984_42240 price42240_42496
theorem price42496_43008 : segment 42496 512 = true := join_segments (i := 42496) (a := 256) (b := 256) price42496_42752 price42752_43008
theorem price43008_43520 : segment 43008 512 = true := join_segments (i := 43008) (a := 256) (b := 256) price43008_43264 price43264_43520
theorem price43520_44032 : segment 43520 512 = true := join_segments (i := 43520) (a := 256) (b := 256) price43520_43776 price43776_44032
theorem price44032_44544 : segment 44032 512 = true := join_segments (i := 44032) (a := 256) (b := 256) price44032_44288 price44288_44544
theorem price44544_45056 : segment 44544 512 = true := join_segments (i := 44544) (a := 256) (b := 256) price44544_44800 price44800_45056
theorem price40960_41984 : segment 40960 1024 = true := join_segments (i := 40960) (a := 512) (b := 512) price40960_41472 price41472_41984
theorem price41984_43008 : segment 41984 1024 = true := join_segments (i := 41984) (a := 512) (b := 512) price41984_42496 price42496_43008
theorem price43008_44032 : segment 43008 1024 = true := join_segments (i := 43008) (a := 512) (b := 512) price43008_43520 price43520_44032
theorem price44032_45056 : segment 44032 1024 = true := join_segments (i := 44032) (a := 512) (b := 512) price44032_44544 price44544_45056
theorem price40960_43008 : segment 40960 2048 = true := join_segments (i := 40960) (a := 1024) (b := 1024) price40960_41984 price41984_43008
theorem price43008_45056 : segment 43008 2048 = true := join_segments (i := 43008) (a := 1024) (b := 1024) price43008_44032 price44032_45056
theorem price40960_45056 : segment 40960 4096 = true := join_segments (i := 40960) (a := 2048) (b := 2048) price40960_43008 price43008_45056
end T22.Price.Dispatch
