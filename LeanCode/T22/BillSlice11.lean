import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price45056_45184 : segment 45056 128 = true := by decide +kernel
theorem price45184_45312 : segment 45184 128 = true := by decide +kernel
theorem price45312_45440 : segment 45312 128 = true := by decide +kernel
theorem price45440_45568 : segment 45440 128 = true := by decide +kernel
theorem price45568_45696 : segment 45568 128 = true := by decide +kernel
theorem price45696_45824 : segment 45696 128 = true := by decide +kernel
theorem price45824_45952 : segment 45824 128 = true := by decide +kernel
theorem price45952_46080 : segment 45952 128 = true := by decide +kernel
theorem price46080_46208 : segment 46080 128 = true := by decide +kernel
theorem price46208_46336 : segment 46208 128 = true := by decide +kernel
theorem price46336_46464 : segment 46336 128 = true := by decide +kernel
theorem price46464_46592 : segment 46464 128 = true := by decide +kernel
theorem price46592_46720 : segment 46592 128 = true := by decide +kernel
theorem price46720_46848 : segment 46720 128 = true := by decide +kernel
theorem price46848_46976 : segment 46848 128 = true := by decide +kernel
theorem price46976_47104 : segment 46976 128 = true := by decide +kernel
theorem price47104_47232 : segment 47104 128 = true := by decide +kernel
theorem price47232_47360 : segment 47232 128 = true := by decide +kernel
theorem price47360_47488 : segment 47360 128 = true := by decide +kernel
theorem price47488_47616 : segment 47488 128 = true := by decide +kernel
theorem price47616_47744 : segment 47616 128 = true := by decide +kernel
theorem price47744_47872 : segment 47744 128 = true := by decide +kernel
theorem price47872_48000 : segment 47872 128 = true := by decide +kernel
theorem price48000_48128 : segment 48000 128 = true := by decide +kernel
theorem price48128_48256 : segment 48128 128 = true := by decide +kernel
theorem price48256_48384 : segment 48256 128 = true := by decide +kernel
theorem price48384_48512 : segment 48384 128 = true := by decide +kernel
theorem price48512_48640 : segment 48512 128 = true := by decide +kernel
theorem price48640_48768 : segment 48640 128 = true := by decide +kernel
theorem price48768_48896 : segment 48768 128 = true := by decide +kernel
theorem price48896_49024 : segment 48896 128 = true := by decide +kernel
theorem price49024_49152 : segment 49024 128 = true := by decide +kernel
theorem price45056_45312 : segment 45056 256 = true := join_segments (i := 45056) (a := 128) (b := 128) price45056_45184 price45184_45312
theorem price45312_45568 : segment 45312 256 = true := join_segments (i := 45312) (a := 128) (b := 128) price45312_45440 price45440_45568
theorem price45568_45824 : segment 45568 256 = true := join_segments (i := 45568) (a := 128) (b := 128) price45568_45696 price45696_45824
theorem price45824_46080 : segment 45824 256 = true := join_segments (i := 45824) (a := 128) (b := 128) price45824_45952 price45952_46080
theorem price46080_46336 : segment 46080 256 = true := join_segments (i := 46080) (a := 128) (b := 128) price46080_46208 price46208_46336
theorem price46336_46592 : segment 46336 256 = true := join_segments (i := 46336) (a := 128) (b := 128) price46336_46464 price46464_46592
theorem price46592_46848 : segment 46592 256 = true := join_segments (i := 46592) (a := 128) (b := 128) price46592_46720 price46720_46848
theorem price46848_47104 : segment 46848 256 = true := join_segments (i := 46848) (a := 128) (b := 128) price46848_46976 price46976_47104
theorem price47104_47360 : segment 47104 256 = true := join_segments (i := 47104) (a := 128) (b := 128) price47104_47232 price47232_47360
theorem price47360_47616 : segment 47360 256 = true := join_segments (i := 47360) (a := 128) (b := 128) price47360_47488 price47488_47616
theorem price47616_47872 : segment 47616 256 = true := join_segments (i := 47616) (a := 128) (b := 128) price47616_47744 price47744_47872
theorem price47872_48128 : segment 47872 256 = true := join_segments (i := 47872) (a := 128) (b := 128) price47872_48000 price48000_48128
theorem price48128_48384 : segment 48128 256 = true := join_segments (i := 48128) (a := 128) (b := 128) price48128_48256 price48256_48384
theorem price48384_48640 : segment 48384 256 = true := join_segments (i := 48384) (a := 128) (b := 128) price48384_48512 price48512_48640
theorem price48640_48896 : segment 48640 256 = true := join_segments (i := 48640) (a := 128) (b := 128) price48640_48768 price48768_48896
theorem price48896_49152 : segment 48896 256 = true := join_segments (i := 48896) (a := 128) (b := 128) price48896_49024 price49024_49152
theorem price45056_45568 : segment 45056 512 = true := join_segments (i := 45056) (a := 256) (b := 256) price45056_45312 price45312_45568
theorem price45568_46080 : segment 45568 512 = true := join_segments (i := 45568) (a := 256) (b := 256) price45568_45824 price45824_46080
theorem price46080_46592 : segment 46080 512 = true := join_segments (i := 46080) (a := 256) (b := 256) price46080_46336 price46336_46592
theorem price46592_47104 : segment 46592 512 = true := join_segments (i := 46592) (a := 256) (b := 256) price46592_46848 price46848_47104
theorem price47104_47616 : segment 47104 512 = true := join_segments (i := 47104) (a := 256) (b := 256) price47104_47360 price47360_47616
theorem price47616_48128 : segment 47616 512 = true := join_segments (i := 47616) (a := 256) (b := 256) price47616_47872 price47872_48128
theorem price48128_48640 : segment 48128 512 = true := join_segments (i := 48128) (a := 256) (b := 256) price48128_48384 price48384_48640
theorem price48640_49152 : segment 48640 512 = true := join_segments (i := 48640) (a := 256) (b := 256) price48640_48896 price48896_49152
theorem price45056_46080 : segment 45056 1024 = true := join_segments (i := 45056) (a := 512) (b := 512) price45056_45568 price45568_46080
theorem price46080_47104 : segment 46080 1024 = true := join_segments (i := 46080) (a := 512) (b := 512) price46080_46592 price46592_47104
theorem price47104_48128 : segment 47104 1024 = true := join_segments (i := 47104) (a := 512) (b := 512) price47104_47616 price47616_48128
theorem price48128_49152 : segment 48128 1024 = true := join_segments (i := 48128) (a := 512) (b := 512) price48128_48640 price48640_49152
theorem price45056_47104 : segment 45056 2048 = true := join_segments (i := 45056) (a := 1024) (b := 1024) price45056_46080 price46080_47104
theorem price47104_49152 : segment 47104 2048 = true := join_segments (i := 47104) (a := 1024) (b := 1024) price47104_48128 price48128_49152
theorem price45056_49152 : segment 45056 4096 = true := join_segments (i := 45056) (a := 2048) (b := 2048) price45056_47104 price47104_49152
end T22.Price.Dispatch
