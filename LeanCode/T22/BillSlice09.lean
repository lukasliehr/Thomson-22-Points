import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price36864_36992 : segment 36864 128 = true := by decide +kernel
theorem price36992_37120 : segment 36992 128 = true := by decide +kernel
theorem price37120_37248 : segment 37120 128 = true := by decide +kernel
theorem price37248_37376 : segment 37248 128 = true := by decide +kernel
theorem price37376_37504 : segment 37376 128 = true := by decide +kernel
theorem price37504_37632 : segment 37504 128 = true := by decide +kernel
theorem price37632_37760 : segment 37632 128 = true := by decide +kernel
theorem price37760_37888 : segment 37760 128 = true := by decide +kernel
theorem price37888_38016 : segment 37888 128 = true := by decide +kernel
theorem price38016_38144 : segment 38016 128 = true := by decide +kernel
theorem price38144_38272 : segment 38144 128 = true := by decide +kernel
theorem price38272_38400 : segment 38272 128 = true := by decide +kernel
theorem price38400_38528 : segment 38400 128 = true := by decide +kernel
theorem price38528_38656 : segment 38528 128 = true := by decide +kernel
theorem price38656_38784 : segment 38656 128 = true := by decide +kernel
theorem price38784_38912 : segment 38784 128 = true := by decide +kernel
theorem price38912_39040 : segment 38912 128 = true := by decide +kernel
theorem price39040_39168 : segment 39040 128 = true := by decide +kernel
theorem price39168_39296 : segment 39168 128 = true := by decide +kernel
theorem price39296_39424 : segment 39296 128 = true := by decide +kernel
theorem price39424_39552 : segment 39424 128 = true := by decide +kernel
theorem price39552_39680 : segment 39552 128 = true := by decide +kernel
theorem price39680_39808 : segment 39680 128 = true := by decide +kernel
theorem price39808_39936 : segment 39808 128 = true := by decide +kernel
theorem price39936_40064 : segment 39936 128 = true := by decide +kernel
theorem price40064_40192 : segment 40064 128 = true := by decide +kernel
theorem price40192_40320 : segment 40192 128 = true := by decide +kernel
theorem price40320_40448 : segment 40320 128 = true := by decide +kernel
theorem price40448_40576 : segment 40448 128 = true := by decide +kernel
theorem price40576_40704 : segment 40576 128 = true := by decide +kernel
theorem price40704_40832 : segment 40704 128 = true := by decide +kernel
theorem price40832_40960 : segment 40832 128 = true := by decide +kernel
theorem price36864_37120 : segment 36864 256 = true := join_segments (i := 36864) (a := 128) (b := 128) price36864_36992 price36992_37120
theorem price37120_37376 : segment 37120 256 = true := join_segments (i := 37120) (a := 128) (b := 128) price37120_37248 price37248_37376
theorem price37376_37632 : segment 37376 256 = true := join_segments (i := 37376) (a := 128) (b := 128) price37376_37504 price37504_37632
theorem price37632_37888 : segment 37632 256 = true := join_segments (i := 37632) (a := 128) (b := 128) price37632_37760 price37760_37888
theorem price37888_38144 : segment 37888 256 = true := join_segments (i := 37888) (a := 128) (b := 128) price37888_38016 price38016_38144
theorem price38144_38400 : segment 38144 256 = true := join_segments (i := 38144) (a := 128) (b := 128) price38144_38272 price38272_38400
theorem price38400_38656 : segment 38400 256 = true := join_segments (i := 38400) (a := 128) (b := 128) price38400_38528 price38528_38656
theorem price38656_38912 : segment 38656 256 = true := join_segments (i := 38656) (a := 128) (b := 128) price38656_38784 price38784_38912
theorem price38912_39168 : segment 38912 256 = true := join_segments (i := 38912) (a := 128) (b := 128) price38912_39040 price39040_39168
theorem price39168_39424 : segment 39168 256 = true := join_segments (i := 39168) (a := 128) (b := 128) price39168_39296 price39296_39424
theorem price39424_39680 : segment 39424 256 = true := join_segments (i := 39424) (a := 128) (b := 128) price39424_39552 price39552_39680
theorem price39680_39936 : segment 39680 256 = true := join_segments (i := 39680) (a := 128) (b := 128) price39680_39808 price39808_39936
theorem price39936_40192 : segment 39936 256 = true := join_segments (i := 39936) (a := 128) (b := 128) price39936_40064 price40064_40192
theorem price40192_40448 : segment 40192 256 = true := join_segments (i := 40192) (a := 128) (b := 128) price40192_40320 price40320_40448
theorem price40448_40704 : segment 40448 256 = true := join_segments (i := 40448) (a := 128) (b := 128) price40448_40576 price40576_40704
theorem price40704_40960 : segment 40704 256 = true := join_segments (i := 40704) (a := 128) (b := 128) price40704_40832 price40832_40960
theorem price36864_37376 : segment 36864 512 = true := join_segments (i := 36864) (a := 256) (b := 256) price36864_37120 price37120_37376
theorem price37376_37888 : segment 37376 512 = true := join_segments (i := 37376) (a := 256) (b := 256) price37376_37632 price37632_37888
theorem price37888_38400 : segment 37888 512 = true := join_segments (i := 37888) (a := 256) (b := 256) price37888_38144 price38144_38400
theorem price38400_38912 : segment 38400 512 = true := join_segments (i := 38400) (a := 256) (b := 256) price38400_38656 price38656_38912
theorem price38912_39424 : segment 38912 512 = true := join_segments (i := 38912) (a := 256) (b := 256) price38912_39168 price39168_39424
theorem price39424_39936 : segment 39424 512 = true := join_segments (i := 39424) (a := 256) (b := 256) price39424_39680 price39680_39936
theorem price39936_40448 : segment 39936 512 = true := join_segments (i := 39936) (a := 256) (b := 256) price39936_40192 price40192_40448
theorem price40448_40960 : segment 40448 512 = true := join_segments (i := 40448) (a := 256) (b := 256) price40448_40704 price40704_40960
theorem price36864_37888 : segment 36864 1024 = true := join_segments (i := 36864) (a := 512) (b := 512) price36864_37376 price37376_37888
theorem price37888_38912 : segment 37888 1024 = true := join_segments (i := 37888) (a := 512) (b := 512) price37888_38400 price38400_38912
theorem price38912_39936 : segment 38912 1024 = true := join_segments (i := 38912) (a := 512) (b := 512) price38912_39424 price39424_39936
theorem price39936_40960 : segment 39936 1024 = true := join_segments (i := 39936) (a := 512) (b := 512) price39936_40448 price40448_40960
theorem price36864_38912 : segment 36864 2048 = true := join_segments (i := 36864) (a := 1024) (b := 1024) price36864_37888 price37888_38912
theorem price38912_40960 : segment 38912 2048 = true := join_segments (i := 38912) (a := 1024) (b := 1024) price38912_39936 price39936_40960
theorem price36864_40960 : segment 36864 4096 = true := join_segments (i := 36864) (a := 2048) (b := 2048) price36864_38912 price38912_40960
end T22.Price.Dispatch
