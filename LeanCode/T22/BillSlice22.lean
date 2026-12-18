import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price90112_90240 : segment 90112 128 = true := by decide +kernel
theorem price90240_90368 : segment 90240 128 = true := by decide +kernel
theorem price90368_90496 : segment 90368 128 = true := by decide +kernel
theorem price90496_90624 : segment 90496 128 = true := by decide +kernel
theorem price90624_90752 : segment 90624 128 = true := by decide +kernel
theorem price90752_90880 : segment 90752 128 = true := by decide +kernel
theorem price90880_91008 : segment 90880 128 = true := by decide +kernel
theorem price91008_91136 : segment 91008 128 = true := by decide +kernel
theorem price91136_91264 : segment 91136 128 = true := by decide +kernel
theorem price91264_91392 : segment 91264 128 = true := by decide +kernel
theorem price91392_91520 : segment 91392 128 = true := by decide +kernel
theorem price91520_91648 : segment 91520 128 = true := by decide +kernel
theorem price91648_91776 : segment 91648 128 = true := by decide +kernel
theorem price91776_91904 : segment 91776 128 = true := by decide +kernel
theorem price91904_92032 : segment 91904 128 = true := by decide +kernel
theorem price92032_92160 : segment 92032 128 = true := by decide +kernel
theorem price92160_92288 : segment 92160 128 = true := by decide +kernel
theorem price92288_92416 : segment 92288 128 = true := by decide +kernel
theorem price92416_92544 : segment 92416 128 = true := by decide +kernel
theorem price92544_92672 : segment 92544 128 = true := by decide +kernel
theorem price92672_92800 : segment 92672 128 = true := by decide +kernel
theorem price92800_92928 : segment 92800 128 = true := by decide +kernel
theorem price92928_93056 : segment 92928 128 = true := by decide +kernel
theorem price93056_93184 : segment 93056 128 = true := by decide +kernel
theorem price93184_93312 : segment 93184 128 = true := by decide +kernel
theorem price93312_93440 : segment 93312 128 = true := by decide +kernel
theorem price93440_93568 : segment 93440 128 = true := by decide +kernel
theorem price93568_93696 : segment 93568 128 = true := by decide +kernel
theorem price93696_93824 : segment 93696 128 = true := by decide +kernel
theorem price93824_93952 : segment 93824 128 = true := by decide +kernel
theorem price93952_94080 : segment 93952 128 = true := by decide +kernel
theorem price94080_94208 : segment 94080 128 = true := by decide +kernel
theorem price90112_90368 : segment 90112 256 = true := join_segments (i := 90112) (a := 128) (b := 128) price90112_90240 price90240_90368
theorem price90368_90624 : segment 90368 256 = true := join_segments (i := 90368) (a := 128) (b := 128) price90368_90496 price90496_90624
theorem price90624_90880 : segment 90624 256 = true := join_segments (i := 90624) (a := 128) (b := 128) price90624_90752 price90752_90880
theorem price90880_91136 : segment 90880 256 = true := join_segments (i := 90880) (a := 128) (b := 128) price90880_91008 price91008_91136
theorem price91136_91392 : segment 91136 256 = true := join_segments (i := 91136) (a := 128) (b := 128) price91136_91264 price91264_91392
theorem price91392_91648 : segment 91392 256 = true := join_segments (i := 91392) (a := 128) (b := 128) price91392_91520 price91520_91648
theorem price91648_91904 : segment 91648 256 = true := join_segments (i := 91648) (a := 128) (b := 128) price91648_91776 price91776_91904
theorem price91904_92160 : segment 91904 256 = true := join_segments (i := 91904) (a := 128) (b := 128) price91904_92032 price92032_92160
theorem price92160_92416 : segment 92160 256 = true := join_segments (i := 92160) (a := 128) (b := 128) price92160_92288 price92288_92416
theorem price92416_92672 : segment 92416 256 = true := join_segments (i := 92416) (a := 128) (b := 128) price92416_92544 price92544_92672
theorem price92672_92928 : segment 92672 256 = true := join_segments (i := 92672) (a := 128) (b := 128) price92672_92800 price92800_92928
theorem price92928_93184 : segment 92928 256 = true := join_segments (i := 92928) (a := 128) (b := 128) price92928_93056 price93056_93184
theorem price93184_93440 : segment 93184 256 = true := join_segments (i := 93184) (a := 128) (b := 128) price93184_93312 price93312_93440
theorem price93440_93696 : segment 93440 256 = true := join_segments (i := 93440) (a := 128) (b := 128) price93440_93568 price93568_93696
theorem price93696_93952 : segment 93696 256 = true := join_segments (i := 93696) (a := 128) (b := 128) price93696_93824 price93824_93952
theorem price93952_94208 : segment 93952 256 = true := join_segments (i := 93952) (a := 128) (b := 128) price93952_94080 price94080_94208
theorem price90112_90624 : segment 90112 512 = true := join_segments (i := 90112) (a := 256) (b := 256) price90112_90368 price90368_90624
theorem price90624_91136 : segment 90624 512 = true := join_segments (i := 90624) (a := 256) (b := 256) price90624_90880 price90880_91136
theorem price91136_91648 : segment 91136 512 = true := join_segments (i := 91136) (a := 256) (b := 256) price91136_91392 price91392_91648
theorem price91648_92160 : segment 91648 512 = true := join_segments (i := 91648) (a := 256) (b := 256) price91648_91904 price91904_92160
theorem price92160_92672 : segment 92160 512 = true := join_segments (i := 92160) (a := 256) (b := 256) price92160_92416 price92416_92672
theorem price92672_93184 : segment 92672 512 = true := join_segments (i := 92672) (a := 256) (b := 256) price92672_92928 price92928_93184
theorem price93184_93696 : segment 93184 512 = true := join_segments (i := 93184) (a := 256) (b := 256) price93184_93440 price93440_93696
theorem price93696_94208 : segment 93696 512 = true := join_segments (i := 93696) (a := 256) (b := 256) price93696_93952 price93952_94208
theorem price90112_91136 : segment 90112 1024 = true := join_segments (i := 90112) (a := 512) (b := 512) price90112_90624 price90624_91136
theorem price91136_92160 : segment 91136 1024 = true := join_segments (i := 91136) (a := 512) (b := 512) price91136_91648 price91648_92160
theorem price92160_93184 : segment 92160 1024 = true := join_segments (i := 92160) (a := 512) (b := 512) price92160_92672 price92672_93184
theorem price93184_94208 : segment 93184 1024 = true := join_segments (i := 93184) (a := 512) (b := 512) price93184_93696 price93696_94208
theorem price90112_92160 : segment 90112 2048 = true := join_segments (i := 90112) (a := 1024) (b := 1024) price90112_91136 price91136_92160
theorem price92160_94208 : segment 92160 2048 = true := join_segments (i := 92160) (a := 1024) (b := 1024) price92160_93184 price93184_94208
theorem price90112_94208 : segment 90112 4096 = true := join_segments (i := 90112) (a := 2048) (b := 2048) price90112_92160 price92160_94208
end T22.Price.Dispatch
