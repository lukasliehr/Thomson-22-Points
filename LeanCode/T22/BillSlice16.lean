import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price65536_65664 : segment 65536 128 = true := by decide +kernel
theorem price65664_65792 : segment 65664 128 = true := by decide +kernel
theorem price65792_65920 : segment 65792 128 = true := by decide +kernel
theorem price65920_66048 : segment 65920 128 = true := by decide +kernel
theorem price66048_66176 : segment 66048 128 = true := by decide +kernel
theorem price66176_66304 : segment 66176 128 = true := by decide +kernel
theorem price66304_66432 : segment 66304 128 = true := by decide +kernel
theorem price66432_66560 : segment 66432 128 = true := by decide +kernel
theorem price66560_66688 : segment 66560 128 = true := by decide +kernel
theorem price66688_66816 : segment 66688 128 = true := by decide +kernel
theorem price66816_66944 : segment 66816 128 = true := by decide +kernel
theorem price66944_67072 : segment 66944 128 = true := by decide +kernel
theorem price67072_67200 : segment 67072 128 = true := by decide +kernel
theorem price67200_67328 : segment 67200 128 = true := by decide +kernel
theorem price67328_67456 : segment 67328 128 = true := by decide +kernel
theorem price67456_67584 : segment 67456 128 = true := by decide +kernel
theorem price67584_67712 : segment 67584 128 = true := by decide +kernel
theorem price67712_67840 : segment 67712 128 = true := by decide +kernel
theorem price67840_67968 : segment 67840 128 = true := by decide +kernel
theorem price67968_68096 : segment 67968 128 = true := by decide +kernel
theorem price68096_68224 : segment 68096 128 = true := by decide +kernel
theorem price68224_68352 : segment 68224 128 = true := by decide +kernel
theorem price68352_68480 : segment 68352 128 = true := by decide +kernel
theorem price68480_68608 : segment 68480 128 = true := by decide +kernel
theorem price68608_68736 : segment 68608 128 = true := by decide +kernel
theorem price68736_68864 : segment 68736 128 = true := by decide +kernel
theorem price68864_68992 : segment 68864 128 = true := by decide +kernel
theorem price68992_69120 : segment 68992 128 = true := by decide +kernel
theorem price69120_69248 : segment 69120 128 = true := by decide +kernel
theorem price69248_69376 : segment 69248 128 = true := by decide +kernel
theorem price69376_69504 : segment 69376 128 = true := by decide +kernel
theorem price69504_69632 : segment 69504 128 = true := by decide +kernel
theorem price65536_65792 : segment 65536 256 = true := join_segments (i := 65536) (a := 128) (b := 128) price65536_65664 price65664_65792
theorem price65792_66048 : segment 65792 256 = true := join_segments (i := 65792) (a := 128) (b := 128) price65792_65920 price65920_66048
theorem price66048_66304 : segment 66048 256 = true := join_segments (i := 66048) (a := 128) (b := 128) price66048_66176 price66176_66304
theorem price66304_66560 : segment 66304 256 = true := join_segments (i := 66304) (a := 128) (b := 128) price66304_66432 price66432_66560
theorem price66560_66816 : segment 66560 256 = true := join_segments (i := 66560) (a := 128) (b := 128) price66560_66688 price66688_66816
theorem price66816_67072 : segment 66816 256 = true := join_segments (i := 66816) (a := 128) (b := 128) price66816_66944 price66944_67072
theorem price67072_67328 : segment 67072 256 = true := join_segments (i := 67072) (a := 128) (b := 128) price67072_67200 price67200_67328
theorem price67328_67584 : segment 67328 256 = true := join_segments (i := 67328) (a := 128) (b := 128) price67328_67456 price67456_67584
theorem price67584_67840 : segment 67584 256 = true := join_segments (i := 67584) (a := 128) (b := 128) price67584_67712 price67712_67840
theorem price67840_68096 : segment 67840 256 = true := join_segments (i := 67840) (a := 128) (b := 128) price67840_67968 price67968_68096
theorem price68096_68352 : segment 68096 256 = true := join_segments (i := 68096) (a := 128) (b := 128) price68096_68224 price68224_68352
theorem price68352_68608 : segment 68352 256 = true := join_segments (i := 68352) (a := 128) (b := 128) price68352_68480 price68480_68608
theorem price68608_68864 : segment 68608 256 = true := join_segments (i := 68608) (a := 128) (b := 128) price68608_68736 price68736_68864
theorem price68864_69120 : segment 68864 256 = true := join_segments (i := 68864) (a := 128) (b := 128) price68864_68992 price68992_69120
theorem price69120_69376 : segment 69120 256 = true := join_segments (i := 69120) (a := 128) (b := 128) price69120_69248 price69248_69376
theorem price69376_69632 : segment 69376 256 = true := join_segments (i := 69376) (a := 128) (b := 128) price69376_69504 price69504_69632
theorem price65536_66048 : segment 65536 512 = true := join_segments (i := 65536) (a := 256) (b := 256) price65536_65792 price65792_66048
theorem price66048_66560 : segment 66048 512 = true := join_segments (i := 66048) (a := 256) (b := 256) price66048_66304 price66304_66560
theorem price66560_67072 : segment 66560 512 = true := join_segments (i := 66560) (a := 256) (b := 256) price66560_66816 price66816_67072
theorem price67072_67584 : segment 67072 512 = true := join_segments (i := 67072) (a := 256) (b := 256) price67072_67328 price67328_67584
theorem price67584_68096 : segment 67584 512 = true := join_segments (i := 67584) (a := 256) (b := 256) price67584_67840 price67840_68096
theorem price68096_68608 : segment 68096 512 = true := join_segments (i := 68096) (a := 256) (b := 256) price68096_68352 price68352_68608
theorem price68608_69120 : segment 68608 512 = true := join_segments (i := 68608) (a := 256) (b := 256) price68608_68864 price68864_69120
theorem price69120_69632 : segment 69120 512 = true := join_segments (i := 69120) (a := 256) (b := 256) price69120_69376 price69376_69632
theorem price65536_66560 : segment 65536 1024 = true := join_segments (i := 65536) (a := 512) (b := 512) price65536_66048 price66048_66560
theorem price66560_67584 : segment 66560 1024 = true := join_segments (i := 66560) (a := 512) (b := 512) price66560_67072 price67072_67584
theorem price67584_68608 : segment 67584 1024 = true := join_segments (i := 67584) (a := 512) (b := 512) price67584_68096 price68096_68608
theorem price68608_69632 : segment 68608 1024 = true := join_segments (i := 68608) (a := 512) (b := 512) price68608_69120 price69120_69632
theorem price65536_67584 : segment 65536 2048 = true := join_segments (i := 65536) (a := 1024) (b := 1024) price65536_66560 price66560_67584
theorem price67584_69632 : segment 67584 2048 = true := join_segments (i := 67584) (a := 1024) (b := 1024) price67584_68608 price68608_69632
theorem price65536_69632 : segment 65536 4096 = true := join_segments (i := 65536) (a := 2048) (b := 2048) price65536_67584 price67584_69632
end T22.Price.Dispatch
