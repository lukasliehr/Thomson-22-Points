import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price8192_8320 : segment 8192 128 = true := by decide +kernel
theorem price8320_8448 : segment 8320 128 = true := by decide +kernel
theorem price8448_8576 : segment 8448 128 = true := by decide +kernel
theorem price8576_8704 : segment 8576 128 = true := by decide +kernel
theorem price8704_8832 : segment 8704 128 = true := by decide +kernel
theorem price8832_8960 : segment 8832 128 = true := by decide +kernel
theorem price8960_9088 : segment 8960 128 = true := by decide +kernel
theorem price9088_9216 : segment 9088 128 = true := by decide +kernel
theorem price9216_9344 : segment 9216 128 = true := by decide +kernel
theorem price9344_9472 : segment 9344 128 = true := by decide +kernel
theorem price9472_9600 : segment 9472 128 = true := by decide +kernel
theorem price9600_9728 : segment 9600 128 = true := by decide +kernel
theorem price9728_9856 : segment 9728 128 = true := by decide +kernel
theorem price9856_9984 : segment 9856 128 = true := by decide +kernel
theorem price9984_10112 : segment 9984 128 = true := by decide +kernel
theorem price10112_10240 : segment 10112 128 = true := by decide +kernel
theorem price10240_10368 : segment 10240 128 = true := by decide +kernel
theorem price10368_10496 : segment 10368 128 = true := by decide +kernel
theorem price10496_10624 : segment 10496 128 = true := by decide +kernel
theorem price10624_10752 : segment 10624 128 = true := by decide +kernel
theorem price10752_10880 : segment 10752 128 = true := by decide +kernel
theorem price10880_11008 : segment 10880 128 = true := by decide +kernel
theorem price11008_11136 : segment 11008 128 = true := by decide +kernel
theorem price11136_11264 : segment 11136 128 = true := by decide +kernel
theorem price11264_11392 : segment 11264 128 = true := by decide +kernel
theorem price11392_11520 : segment 11392 128 = true := by decide +kernel
theorem price11520_11648 : segment 11520 128 = true := by decide +kernel
theorem price11648_11776 : segment 11648 128 = true := by decide +kernel
theorem price11776_11904 : segment 11776 128 = true := by decide +kernel
theorem price11904_12032 : segment 11904 128 = true := by decide +kernel
theorem price12032_12160 : segment 12032 128 = true := by decide +kernel
theorem price12160_12288 : segment 12160 128 = true := by decide +kernel
theorem price8192_8448 : segment 8192 256 = true := join_segments (i := 8192) (a := 128) (b := 128) price8192_8320 price8320_8448
theorem price8448_8704 : segment 8448 256 = true := join_segments (i := 8448) (a := 128) (b := 128) price8448_8576 price8576_8704
theorem price8704_8960 : segment 8704 256 = true := join_segments (i := 8704) (a := 128) (b := 128) price8704_8832 price8832_8960
theorem price8960_9216 : segment 8960 256 = true := join_segments (i := 8960) (a := 128) (b := 128) price8960_9088 price9088_9216
theorem price9216_9472 : segment 9216 256 = true := join_segments (i := 9216) (a := 128) (b := 128) price9216_9344 price9344_9472
theorem price9472_9728 : segment 9472 256 = true := join_segments (i := 9472) (a := 128) (b := 128) price9472_9600 price9600_9728
theorem price9728_9984 : segment 9728 256 = true := join_segments (i := 9728) (a := 128) (b := 128) price9728_9856 price9856_9984
theorem price9984_10240 : segment 9984 256 = true := join_segments (i := 9984) (a := 128) (b := 128) price9984_10112 price10112_10240
theorem price10240_10496 : segment 10240 256 = true := join_segments (i := 10240) (a := 128) (b := 128) price10240_10368 price10368_10496
theorem price10496_10752 : segment 10496 256 = true := join_segments (i := 10496) (a := 128) (b := 128) price10496_10624 price10624_10752
theorem price10752_11008 : segment 10752 256 = true := join_segments (i := 10752) (a := 128) (b := 128) price10752_10880 price10880_11008
theorem price11008_11264 : segment 11008 256 = true := join_segments (i := 11008) (a := 128) (b := 128) price11008_11136 price11136_11264
theorem price11264_11520 : segment 11264 256 = true := join_segments (i := 11264) (a := 128) (b := 128) price11264_11392 price11392_11520
theorem price11520_11776 : segment 11520 256 = true := join_segments (i := 11520) (a := 128) (b := 128) price11520_11648 price11648_11776
theorem price11776_12032 : segment 11776 256 = true := join_segments (i := 11776) (a := 128) (b := 128) price11776_11904 price11904_12032
theorem price12032_12288 : segment 12032 256 = true := join_segments (i := 12032) (a := 128) (b := 128) price12032_12160 price12160_12288
theorem price8192_8704 : segment 8192 512 = true := join_segments (i := 8192) (a := 256) (b := 256) price8192_8448 price8448_8704
theorem price8704_9216 : segment 8704 512 = true := join_segments (i := 8704) (a := 256) (b := 256) price8704_8960 price8960_9216
theorem price9216_9728 : segment 9216 512 = true := join_segments (i := 9216) (a := 256) (b := 256) price9216_9472 price9472_9728
theorem price9728_10240 : segment 9728 512 = true := join_segments (i := 9728) (a := 256) (b := 256) price9728_9984 price9984_10240
theorem price10240_10752 : segment 10240 512 = true := join_segments (i := 10240) (a := 256) (b := 256) price10240_10496 price10496_10752
theorem price10752_11264 : segment 10752 512 = true := join_segments (i := 10752) (a := 256) (b := 256) price10752_11008 price11008_11264
theorem price11264_11776 : segment 11264 512 = true := join_segments (i := 11264) (a := 256) (b := 256) price11264_11520 price11520_11776
theorem price11776_12288 : segment 11776 512 = true := join_segments (i := 11776) (a := 256) (b := 256) price11776_12032 price12032_12288
theorem price8192_9216 : segment 8192 1024 = true := join_segments (i := 8192) (a := 512) (b := 512) price8192_8704 price8704_9216
theorem price9216_10240 : segment 9216 1024 = true := join_segments (i := 9216) (a := 512) (b := 512) price9216_9728 price9728_10240
theorem price10240_11264 : segment 10240 1024 = true := join_segments (i := 10240) (a := 512) (b := 512) price10240_10752 price10752_11264
theorem price11264_12288 : segment 11264 1024 = true := join_segments (i := 11264) (a := 512) (b := 512) price11264_11776 price11776_12288
theorem price8192_10240 : segment 8192 2048 = true := join_segments (i := 8192) (a := 1024) (b := 1024) price8192_9216 price9216_10240
theorem price10240_12288 : segment 10240 2048 = true := join_segments (i := 10240) (a := 1024) (b := 1024) price10240_11264 price11264_12288
theorem price8192_12288 : segment 8192 4096 = true := join_segments (i := 8192) (a := 2048) (b := 2048) price8192_10240 price10240_12288
end T22.Price.Dispatch
