import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price69632_69760 : segment 69632 128 = true := by decide +kernel
theorem price69760_69888 : segment 69760 128 = true := by decide +kernel
theorem price69888_70016 : segment 69888 128 = true := by decide +kernel
theorem price70016_70144 : segment 70016 128 = true := by decide +kernel
theorem price70144_70272 : segment 70144 128 = true := by decide +kernel
theorem price70272_70400 : segment 70272 128 = true := by decide +kernel
theorem price70400_70528 : segment 70400 128 = true := by decide +kernel
theorem price70528_70656 : segment 70528 128 = true := by decide +kernel
theorem price70656_70784 : segment 70656 128 = true := by decide +kernel
theorem price70784_70912 : segment 70784 128 = true := by decide +kernel
theorem price70912_71040 : segment 70912 128 = true := by decide +kernel
theorem price71040_71168 : segment 71040 128 = true := by decide +kernel
theorem price71168_71296 : segment 71168 128 = true := by decide +kernel
theorem price71296_71424 : segment 71296 128 = true := by decide +kernel
theorem price71424_71552 : segment 71424 128 = true := by decide +kernel
theorem price71552_71680 : segment 71552 128 = true := by decide +kernel
theorem price71680_71808 : segment 71680 128 = true := by decide +kernel
theorem price71808_71936 : segment 71808 128 = true := by decide +kernel
theorem price71936_72064 : segment 71936 128 = true := by decide +kernel
theorem price72064_72192 : segment 72064 128 = true := by decide +kernel
theorem price72192_72320 : segment 72192 128 = true := by decide +kernel
theorem price72320_72448 : segment 72320 128 = true := by decide +kernel
theorem price72448_72576 : segment 72448 128 = true := by decide +kernel
theorem price72576_72704 : segment 72576 128 = true := by decide +kernel
theorem price72704_72832 : segment 72704 128 = true := by decide +kernel
theorem price72832_72960 : segment 72832 128 = true := by decide +kernel
theorem price72960_73088 : segment 72960 128 = true := by decide +kernel
theorem price73088_73216 : segment 73088 128 = true := by decide +kernel
theorem price73216_73344 : segment 73216 128 = true := by decide +kernel
theorem price73344_73472 : segment 73344 128 = true := by decide +kernel
theorem price73472_73600 : segment 73472 128 = true := by decide +kernel
theorem price73600_73728 : segment 73600 128 = true := by decide +kernel
theorem price69632_69888 : segment 69632 256 = true := join_segments (i := 69632) (a := 128) (b := 128) price69632_69760 price69760_69888
theorem price69888_70144 : segment 69888 256 = true := join_segments (i := 69888) (a := 128) (b := 128) price69888_70016 price70016_70144
theorem price70144_70400 : segment 70144 256 = true := join_segments (i := 70144) (a := 128) (b := 128) price70144_70272 price70272_70400
theorem price70400_70656 : segment 70400 256 = true := join_segments (i := 70400) (a := 128) (b := 128) price70400_70528 price70528_70656
theorem price70656_70912 : segment 70656 256 = true := join_segments (i := 70656) (a := 128) (b := 128) price70656_70784 price70784_70912
theorem price70912_71168 : segment 70912 256 = true := join_segments (i := 70912) (a := 128) (b := 128) price70912_71040 price71040_71168
theorem price71168_71424 : segment 71168 256 = true := join_segments (i := 71168) (a := 128) (b := 128) price71168_71296 price71296_71424
theorem price71424_71680 : segment 71424 256 = true := join_segments (i := 71424) (a := 128) (b := 128) price71424_71552 price71552_71680
theorem price71680_71936 : segment 71680 256 = true := join_segments (i := 71680) (a := 128) (b := 128) price71680_71808 price71808_71936
theorem price71936_72192 : segment 71936 256 = true := join_segments (i := 71936) (a := 128) (b := 128) price71936_72064 price72064_72192
theorem price72192_72448 : segment 72192 256 = true := join_segments (i := 72192) (a := 128) (b := 128) price72192_72320 price72320_72448
theorem price72448_72704 : segment 72448 256 = true := join_segments (i := 72448) (a := 128) (b := 128) price72448_72576 price72576_72704
theorem price72704_72960 : segment 72704 256 = true := join_segments (i := 72704) (a := 128) (b := 128) price72704_72832 price72832_72960
theorem price72960_73216 : segment 72960 256 = true := join_segments (i := 72960) (a := 128) (b := 128) price72960_73088 price73088_73216
theorem price73216_73472 : segment 73216 256 = true := join_segments (i := 73216) (a := 128) (b := 128) price73216_73344 price73344_73472
theorem price73472_73728 : segment 73472 256 = true := join_segments (i := 73472) (a := 128) (b := 128) price73472_73600 price73600_73728
theorem price69632_70144 : segment 69632 512 = true := join_segments (i := 69632) (a := 256) (b := 256) price69632_69888 price69888_70144
theorem price70144_70656 : segment 70144 512 = true := join_segments (i := 70144) (a := 256) (b := 256) price70144_70400 price70400_70656
theorem price70656_71168 : segment 70656 512 = true := join_segments (i := 70656) (a := 256) (b := 256) price70656_70912 price70912_71168
theorem price71168_71680 : segment 71168 512 = true := join_segments (i := 71168) (a := 256) (b := 256) price71168_71424 price71424_71680
theorem price71680_72192 : segment 71680 512 = true := join_segments (i := 71680) (a := 256) (b := 256) price71680_71936 price71936_72192
theorem price72192_72704 : segment 72192 512 = true := join_segments (i := 72192) (a := 256) (b := 256) price72192_72448 price72448_72704
theorem price72704_73216 : segment 72704 512 = true := join_segments (i := 72704) (a := 256) (b := 256) price72704_72960 price72960_73216
theorem price73216_73728 : segment 73216 512 = true := join_segments (i := 73216) (a := 256) (b := 256) price73216_73472 price73472_73728
theorem price69632_70656 : segment 69632 1024 = true := join_segments (i := 69632) (a := 512) (b := 512) price69632_70144 price70144_70656
theorem price70656_71680 : segment 70656 1024 = true := join_segments (i := 70656) (a := 512) (b := 512) price70656_71168 price71168_71680
theorem price71680_72704 : segment 71680 1024 = true := join_segments (i := 71680) (a := 512) (b := 512) price71680_72192 price72192_72704
theorem price72704_73728 : segment 72704 1024 = true := join_segments (i := 72704) (a := 512) (b := 512) price72704_73216 price73216_73728
theorem price69632_71680 : segment 69632 2048 = true := join_segments (i := 69632) (a := 1024) (b := 1024) price69632_70656 price70656_71680
theorem price71680_73728 : segment 71680 2048 = true := join_segments (i := 71680) (a := 1024) (b := 1024) price71680_72704 price72704_73728
theorem price69632_73728 : segment 69632 4096 = true := join_segments (i := 69632) (a := 2048) (b := 2048) price69632_71680 price71680_73728
end T22.Price.Dispatch
