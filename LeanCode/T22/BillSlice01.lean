import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price4096_4224 : segment 4096 128 = true := by decide +kernel
theorem price4224_4352 : segment 4224 128 = true := by decide +kernel
theorem price4352_4480 : segment 4352 128 = true := by decide +kernel
theorem price4480_4608 : segment 4480 128 = true := by decide +kernel
theorem price4608_4736 : segment 4608 128 = true := by decide +kernel
theorem price4736_4864 : segment 4736 128 = true := by decide +kernel
theorem price4864_4992 : segment 4864 128 = true := by decide +kernel
theorem price4992_5120 : segment 4992 128 = true := by decide +kernel
theorem price5120_5248 : segment 5120 128 = true := by decide +kernel
theorem price5248_5376 : segment 5248 128 = true := by decide +kernel
theorem price5376_5504 : segment 5376 128 = true := by decide +kernel
theorem price5504_5632 : segment 5504 128 = true := by decide +kernel
theorem price5632_5760 : segment 5632 128 = true := by decide +kernel
theorem price5760_5888 : segment 5760 128 = true := by decide +kernel
theorem price5888_6016 : segment 5888 128 = true := by decide +kernel
theorem price6016_6144 : segment 6016 128 = true := by decide +kernel
theorem price6144_6272 : segment 6144 128 = true := by decide +kernel
theorem price6272_6400 : segment 6272 128 = true := by decide +kernel
theorem price6400_6528 : segment 6400 128 = true := by decide +kernel
theorem price6528_6656 : segment 6528 128 = true := by decide +kernel
theorem price6656_6784 : segment 6656 128 = true := by decide +kernel
theorem price6784_6912 : segment 6784 128 = true := by decide +kernel
theorem price6912_7040 : segment 6912 128 = true := by decide +kernel
theorem price7040_7168 : segment 7040 128 = true := by decide +kernel
theorem price7168_7296 : segment 7168 128 = true := by decide +kernel
theorem price7296_7424 : segment 7296 128 = true := by decide +kernel
theorem price7424_7552 : segment 7424 128 = true := by decide +kernel
theorem price7552_7680 : segment 7552 128 = true := by decide +kernel
theorem price7680_7808 : segment 7680 128 = true := by decide +kernel
theorem price7808_7936 : segment 7808 128 = true := by decide +kernel
theorem price7936_8064 : segment 7936 128 = true := by decide +kernel
theorem price8064_8192 : segment 8064 128 = true := by decide +kernel
theorem price4096_4352 : segment 4096 256 = true := join_segments (i := 4096) (a := 128) (b := 128) price4096_4224 price4224_4352
theorem price4352_4608 : segment 4352 256 = true := join_segments (i := 4352) (a := 128) (b := 128) price4352_4480 price4480_4608
theorem price4608_4864 : segment 4608 256 = true := join_segments (i := 4608) (a := 128) (b := 128) price4608_4736 price4736_4864
theorem price4864_5120 : segment 4864 256 = true := join_segments (i := 4864) (a := 128) (b := 128) price4864_4992 price4992_5120
theorem price5120_5376 : segment 5120 256 = true := join_segments (i := 5120) (a := 128) (b := 128) price5120_5248 price5248_5376
theorem price5376_5632 : segment 5376 256 = true := join_segments (i := 5376) (a := 128) (b := 128) price5376_5504 price5504_5632
theorem price5632_5888 : segment 5632 256 = true := join_segments (i := 5632) (a := 128) (b := 128) price5632_5760 price5760_5888
theorem price5888_6144 : segment 5888 256 = true := join_segments (i := 5888) (a := 128) (b := 128) price5888_6016 price6016_6144
theorem price6144_6400 : segment 6144 256 = true := join_segments (i := 6144) (a := 128) (b := 128) price6144_6272 price6272_6400
theorem price6400_6656 : segment 6400 256 = true := join_segments (i := 6400) (a := 128) (b := 128) price6400_6528 price6528_6656
theorem price6656_6912 : segment 6656 256 = true := join_segments (i := 6656) (a := 128) (b := 128) price6656_6784 price6784_6912
theorem price6912_7168 : segment 6912 256 = true := join_segments (i := 6912) (a := 128) (b := 128) price6912_7040 price7040_7168
theorem price7168_7424 : segment 7168 256 = true := join_segments (i := 7168) (a := 128) (b := 128) price7168_7296 price7296_7424
theorem price7424_7680 : segment 7424 256 = true := join_segments (i := 7424) (a := 128) (b := 128) price7424_7552 price7552_7680
theorem price7680_7936 : segment 7680 256 = true := join_segments (i := 7680) (a := 128) (b := 128) price7680_7808 price7808_7936
theorem price7936_8192 : segment 7936 256 = true := join_segments (i := 7936) (a := 128) (b := 128) price7936_8064 price8064_8192
theorem price4096_4608 : segment 4096 512 = true := join_segments (i := 4096) (a := 256) (b := 256) price4096_4352 price4352_4608
theorem price4608_5120 : segment 4608 512 = true := join_segments (i := 4608) (a := 256) (b := 256) price4608_4864 price4864_5120
theorem price5120_5632 : segment 5120 512 = true := join_segments (i := 5120) (a := 256) (b := 256) price5120_5376 price5376_5632
theorem price5632_6144 : segment 5632 512 = true := join_segments (i := 5632) (a := 256) (b := 256) price5632_5888 price5888_6144
theorem price6144_6656 : segment 6144 512 = true := join_segments (i := 6144) (a := 256) (b := 256) price6144_6400 price6400_6656
theorem price6656_7168 : segment 6656 512 = true := join_segments (i := 6656) (a := 256) (b := 256) price6656_6912 price6912_7168
theorem price7168_7680 : segment 7168 512 = true := join_segments (i := 7168) (a := 256) (b := 256) price7168_7424 price7424_7680
theorem price7680_8192 : segment 7680 512 = true := join_segments (i := 7680) (a := 256) (b := 256) price7680_7936 price7936_8192
theorem price4096_5120 : segment 4096 1024 = true := join_segments (i := 4096) (a := 512) (b := 512) price4096_4608 price4608_5120
theorem price5120_6144 : segment 5120 1024 = true := join_segments (i := 5120) (a := 512) (b := 512) price5120_5632 price5632_6144
theorem price6144_7168 : segment 6144 1024 = true := join_segments (i := 6144) (a := 512) (b := 512) price6144_6656 price6656_7168
theorem price7168_8192 : segment 7168 1024 = true := join_segments (i := 7168) (a := 512) (b := 512) price7168_7680 price7680_8192
theorem price4096_6144 : segment 4096 2048 = true := join_segments (i := 4096) (a := 1024) (b := 1024) price4096_5120 price5120_6144
theorem price6144_8192 : segment 6144 2048 = true := join_segments (i := 6144) (a := 1024) (b := 1024) price6144_7168 price7168_8192
theorem price4096_8192 : segment 4096 4096 = true := join_segments (i := 4096) (a := 2048) (b := 2048) price4096_6144 price6144_8192
end T22.Price.Dispatch
