import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price61440_61568 : segment 61440 128 = true := by decide +kernel
theorem price61568_61696 : segment 61568 128 = true := by decide +kernel
theorem price61696_61824 : segment 61696 128 = true := by decide +kernel
theorem price61824_61952 : segment 61824 128 = true := by decide +kernel
theorem price61952_62080 : segment 61952 128 = true := by decide +kernel
theorem price62080_62208 : segment 62080 128 = true := by decide +kernel
theorem price62208_62336 : segment 62208 128 = true := by decide +kernel
theorem price62336_62464 : segment 62336 128 = true := by decide +kernel
theorem price62464_62592 : segment 62464 128 = true := by decide +kernel
theorem price62592_62720 : segment 62592 128 = true := by decide +kernel
theorem price62720_62848 : segment 62720 128 = true := by decide +kernel
theorem price62848_62976 : segment 62848 128 = true := by decide +kernel
theorem price62976_63104 : segment 62976 128 = true := by decide +kernel
theorem price63104_63232 : segment 63104 128 = true := by decide +kernel
theorem price63232_63360 : segment 63232 128 = true := by decide +kernel
theorem price63360_63488 : segment 63360 128 = true := by decide +kernel
theorem price63488_63616 : segment 63488 128 = true := by decide +kernel
theorem price63616_63744 : segment 63616 128 = true := by decide +kernel
theorem price63744_63872 : segment 63744 128 = true := by decide +kernel
theorem price63872_64000 : segment 63872 128 = true := by decide +kernel
theorem price64000_64128 : segment 64000 128 = true := by decide +kernel
theorem price64128_64256 : segment 64128 128 = true := by decide +kernel
theorem price64256_64384 : segment 64256 128 = true := by decide +kernel
theorem price64384_64512 : segment 64384 128 = true := by decide +kernel
theorem price64512_64640 : segment 64512 128 = true := by decide +kernel
theorem price64640_64768 : segment 64640 128 = true := by decide +kernel
theorem price64768_64896 : segment 64768 128 = true := by decide +kernel
theorem price64896_65024 : segment 64896 128 = true := by decide +kernel
theorem price65024_65152 : segment 65024 128 = true := by decide +kernel
theorem price65152_65280 : segment 65152 128 = true := by decide +kernel
theorem price65280_65408 : segment 65280 128 = true := by decide +kernel
theorem price65408_65536 : segment 65408 128 = true := by decide +kernel
theorem price61440_61696 : segment 61440 256 = true := join_segments (i := 61440) (a := 128) (b := 128) price61440_61568 price61568_61696
theorem price61696_61952 : segment 61696 256 = true := join_segments (i := 61696) (a := 128) (b := 128) price61696_61824 price61824_61952
theorem price61952_62208 : segment 61952 256 = true := join_segments (i := 61952) (a := 128) (b := 128) price61952_62080 price62080_62208
theorem price62208_62464 : segment 62208 256 = true := join_segments (i := 62208) (a := 128) (b := 128) price62208_62336 price62336_62464
theorem price62464_62720 : segment 62464 256 = true := join_segments (i := 62464) (a := 128) (b := 128) price62464_62592 price62592_62720
theorem price62720_62976 : segment 62720 256 = true := join_segments (i := 62720) (a := 128) (b := 128) price62720_62848 price62848_62976
theorem price62976_63232 : segment 62976 256 = true := join_segments (i := 62976) (a := 128) (b := 128) price62976_63104 price63104_63232
theorem price63232_63488 : segment 63232 256 = true := join_segments (i := 63232) (a := 128) (b := 128) price63232_63360 price63360_63488
theorem price63488_63744 : segment 63488 256 = true := join_segments (i := 63488) (a := 128) (b := 128) price63488_63616 price63616_63744
theorem price63744_64000 : segment 63744 256 = true := join_segments (i := 63744) (a := 128) (b := 128) price63744_63872 price63872_64000
theorem price64000_64256 : segment 64000 256 = true := join_segments (i := 64000) (a := 128) (b := 128) price64000_64128 price64128_64256
theorem price64256_64512 : segment 64256 256 = true := join_segments (i := 64256) (a := 128) (b := 128) price64256_64384 price64384_64512
theorem price64512_64768 : segment 64512 256 = true := join_segments (i := 64512) (a := 128) (b := 128) price64512_64640 price64640_64768
theorem price64768_65024 : segment 64768 256 = true := join_segments (i := 64768) (a := 128) (b := 128) price64768_64896 price64896_65024
theorem price65024_65280 : segment 65024 256 = true := join_segments (i := 65024) (a := 128) (b := 128) price65024_65152 price65152_65280
theorem price65280_65536 : segment 65280 256 = true := join_segments (i := 65280) (a := 128) (b := 128) price65280_65408 price65408_65536
theorem price61440_61952 : segment 61440 512 = true := join_segments (i := 61440) (a := 256) (b := 256) price61440_61696 price61696_61952
theorem price61952_62464 : segment 61952 512 = true := join_segments (i := 61952) (a := 256) (b := 256) price61952_62208 price62208_62464
theorem price62464_62976 : segment 62464 512 = true := join_segments (i := 62464) (a := 256) (b := 256) price62464_62720 price62720_62976
theorem price62976_63488 : segment 62976 512 = true := join_segments (i := 62976) (a := 256) (b := 256) price62976_63232 price63232_63488
theorem price63488_64000 : segment 63488 512 = true := join_segments (i := 63488) (a := 256) (b := 256) price63488_63744 price63744_64000
theorem price64000_64512 : segment 64000 512 = true := join_segments (i := 64000) (a := 256) (b := 256) price64000_64256 price64256_64512
theorem price64512_65024 : segment 64512 512 = true := join_segments (i := 64512) (a := 256) (b := 256) price64512_64768 price64768_65024
theorem price65024_65536 : segment 65024 512 = true := join_segments (i := 65024) (a := 256) (b := 256) price65024_65280 price65280_65536
theorem price61440_62464 : segment 61440 1024 = true := join_segments (i := 61440) (a := 512) (b := 512) price61440_61952 price61952_62464
theorem price62464_63488 : segment 62464 1024 = true := join_segments (i := 62464) (a := 512) (b := 512) price62464_62976 price62976_63488
theorem price63488_64512 : segment 63488 1024 = true := join_segments (i := 63488) (a := 512) (b := 512) price63488_64000 price64000_64512
theorem price64512_65536 : segment 64512 1024 = true := join_segments (i := 64512) (a := 512) (b := 512) price64512_65024 price65024_65536
theorem price61440_63488 : segment 61440 2048 = true := join_segments (i := 61440) (a := 1024) (b := 1024) price61440_62464 price62464_63488
theorem price63488_65536 : segment 63488 2048 = true := join_segments (i := 63488) (a := 1024) (b := 1024) price63488_64512 price64512_65536
theorem price61440_65536 : segment 61440 4096 = true := join_segments (i := 61440) (a := 2048) (b := 2048) price61440_63488 price63488_65536
end T22.Price.Dispatch
