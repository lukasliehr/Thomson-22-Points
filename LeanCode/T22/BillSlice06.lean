import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price24576_24704 : segment 24576 128 = true := by decide +kernel
theorem price24704_24832 : segment 24704 128 = true := by decide +kernel
theorem price24832_24960 : segment 24832 128 = true := by decide +kernel
theorem price24960_25088 : segment 24960 128 = true := by decide +kernel
theorem price25088_25216 : segment 25088 128 = true := by decide +kernel
theorem price25216_25344 : segment 25216 128 = true := by decide +kernel
theorem price25344_25472 : segment 25344 128 = true := by decide +kernel
theorem price25472_25600 : segment 25472 128 = true := by decide +kernel
theorem price25600_25728 : segment 25600 128 = true := by decide +kernel
theorem price25728_25856 : segment 25728 128 = true := by decide +kernel
theorem price25856_25984 : segment 25856 128 = true := by decide +kernel
theorem price25984_26112 : segment 25984 128 = true := by decide +kernel
theorem price26112_26240 : segment 26112 128 = true := by decide +kernel
theorem price26240_26368 : segment 26240 128 = true := by decide +kernel
theorem price26368_26496 : segment 26368 128 = true := by decide +kernel
theorem price26496_26624 : segment 26496 128 = true := by decide +kernel
theorem price26624_26752 : segment 26624 128 = true := by decide +kernel
theorem price26752_26880 : segment 26752 128 = true := by decide +kernel
theorem price26880_27008 : segment 26880 128 = true := by decide +kernel
theorem price27008_27136 : segment 27008 128 = true := by decide +kernel
theorem price27136_27264 : segment 27136 128 = true := by decide +kernel
theorem price27264_27392 : segment 27264 128 = true := by decide +kernel
theorem price27392_27520 : segment 27392 128 = true := by decide +kernel
theorem price27520_27648 : segment 27520 128 = true := by decide +kernel
theorem price27648_27776 : segment 27648 128 = true := by decide +kernel
theorem price27776_27904 : segment 27776 128 = true := by decide +kernel
theorem price27904_28032 : segment 27904 128 = true := by decide +kernel
theorem price28032_28160 : segment 28032 128 = true := by decide +kernel
theorem price28160_28288 : segment 28160 128 = true := by decide +kernel
theorem price28288_28416 : segment 28288 128 = true := by decide +kernel
theorem price28416_28544 : segment 28416 128 = true := by decide +kernel
theorem price28544_28672 : segment 28544 128 = true := by decide +kernel
theorem price24576_24832 : segment 24576 256 = true := join_segments (i := 24576) (a := 128) (b := 128) price24576_24704 price24704_24832
theorem price24832_25088 : segment 24832 256 = true := join_segments (i := 24832) (a := 128) (b := 128) price24832_24960 price24960_25088
theorem price25088_25344 : segment 25088 256 = true := join_segments (i := 25088) (a := 128) (b := 128) price25088_25216 price25216_25344
theorem price25344_25600 : segment 25344 256 = true := join_segments (i := 25344) (a := 128) (b := 128) price25344_25472 price25472_25600
theorem price25600_25856 : segment 25600 256 = true := join_segments (i := 25600) (a := 128) (b := 128) price25600_25728 price25728_25856
theorem price25856_26112 : segment 25856 256 = true := join_segments (i := 25856) (a := 128) (b := 128) price25856_25984 price25984_26112
theorem price26112_26368 : segment 26112 256 = true := join_segments (i := 26112) (a := 128) (b := 128) price26112_26240 price26240_26368
theorem price26368_26624 : segment 26368 256 = true := join_segments (i := 26368) (a := 128) (b := 128) price26368_26496 price26496_26624
theorem price26624_26880 : segment 26624 256 = true := join_segments (i := 26624) (a := 128) (b := 128) price26624_26752 price26752_26880
theorem price26880_27136 : segment 26880 256 = true := join_segments (i := 26880) (a := 128) (b := 128) price26880_27008 price27008_27136
theorem price27136_27392 : segment 27136 256 = true := join_segments (i := 27136) (a := 128) (b := 128) price27136_27264 price27264_27392
theorem price27392_27648 : segment 27392 256 = true := join_segments (i := 27392) (a := 128) (b := 128) price27392_27520 price27520_27648
theorem price27648_27904 : segment 27648 256 = true := join_segments (i := 27648) (a := 128) (b := 128) price27648_27776 price27776_27904
theorem price27904_28160 : segment 27904 256 = true := join_segments (i := 27904) (a := 128) (b := 128) price27904_28032 price28032_28160
theorem price28160_28416 : segment 28160 256 = true := join_segments (i := 28160) (a := 128) (b := 128) price28160_28288 price28288_28416
theorem price28416_28672 : segment 28416 256 = true := join_segments (i := 28416) (a := 128) (b := 128) price28416_28544 price28544_28672
theorem price24576_25088 : segment 24576 512 = true := join_segments (i := 24576) (a := 256) (b := 256) price24576_24832 price24832_25088
theorem price25088_25600 : segment 25088 512 = true := join_segments (i := 25088) (a := 256) (b := 256) price25088_25344 price25344_25600
theorem price25600_26112 : segment 25600 512 = true := join_segments (i := 25600) (a := 256) (b := 256) price25600_25856 price25856_26112
theorem price26112_26624 : segment 26112 512 = true := join_segments (i := 26112) (a := 256) (b := 256) price26112_26368 price26368_26624
theorem price26624_27136 : segment 26624 512 = true := join_segments (i := 26624) (a := 256) (b := 256) price26624_26880 price26880_27136
theorem price27136_27648 : segment 27136 512 = true := join_segments (i := 27136) (a := 256) (b := 256) price27136_27392 price27392_27648
theorem price27648_28160 : segment 27648 512 = true := join_segments (i := 27648) (a := 256) (b := 256) price27648_27904 price27904_28160
theorem price28160_28672 : segment 28160 512 = true := join_segments (i := 28160) (a := 256) (b := 256) price28160_28416 price28416_28672
theorem price24576_25600 : segment 24576 1024 = true := join_segments (i := 24576) (a := 512) (b := 512) price24576_25088 price25088_25600
theorem price25600_26624 : segment 25600 1024 = true := join_segments (i := 25600) (a := 512) (b := 512) price25600_26112 price26112_26624
theorem price26624_27648 : segment 26624 1024 = true := join_segments (i := 26624) (a := 512) (b := 512) price26624_27136 price27136_27648
theorem price27648_28672 : segment 27648 1024 = true := join_segments (i := 27648) (a := 512) (b := 512) price27648_28160 price28160_28672
theorem price24576_26624 : segment 24576 2048 = true := join_segments (i := 24576) (a := 1024) (b := 1024) price24576_25600 price25600_26624
theorem price26624_28672 : segment 26624 2048 = true := join_segments (i := 26624) (a := 1024) (b := 1024) price26624_27648 price27648_28672
theorem price24576_28672 : segment 24576 4096 = true := join_segments (i := 24576) (a := 2048) (b := 2048) price24576_26624 price26624_28672
end T22.Price.Dispatch
