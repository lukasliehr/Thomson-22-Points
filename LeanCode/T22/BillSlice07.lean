import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price28672_28800 : segment 28672 128 = true := by decide +kernel
theorem price28800_28928 : segment 28800 128 = true := by decide +kernel
theorem price28928_29056 : segment 28928 128 = true := by decide +kernel
theorem price29056_29184 : segment 29056 128 = true := by decide +kernel
theorem price29184_29312 : segment 29184 128 = true := by decide +kernel
theorem price29312_29440 : segment 29312 128 = true := by decide +kernel
theorem price29440_29568 : segment 29440 128 = true := by decide +kernel
theorem price29568_29696 : segment 29568 128 = true := by decide +kernel
theorem price29696_29824 : segment 29696 128 = true := by decide +kernel
theorem price29824_29952 : segment 29824 128 = true := by decide +kernel
theorem price29952_30080 : segment 29952 128 = true := by decide +kernel
theorem price30080_30208 : segment 30080 128 = true := by decide +kernel
theorem price30208_30336 : segment 30208 128 = true := by decide +kernel
theorem price30336_30464 : segment 30336 128 = true := by decide +kernel
theorem price30464_30592 : segment 30464 128 = true := by decide +kernel
theorem price30592_30720 : segment 30592 128 = true := by decide +kernel
theorem price30720_30848 : segment 30720 128 = true := by decide +kernel
theorem price30848_30976 : segment 30848 128 = true := by decide +kernel
theorem price30976_31104 : segment 30976 128 = true := by decide +kernel
theorem price31104_31232 : segment 31104 128 = true := by decide +kernel
theorem price31232_31360 : segment 31232 128 = true := by decide +kernel
theorem price31360_31488 : segment 31360 128 = true := by decide +kernel
theorem price31488_31616 : segment 31488 128 = true := by decide +kernel
theorem price31616_31744 : segment 31616 128 = true := by decide +kernel
theorem price31744_31872 : segment 31744 128 = true := by decide +kernel
theorem price31872_32000 : segment 31872 128 = true := by decide +kernel
theorem price32000_32128 : segment 32000 128 = true := by decide +kernel
theorem price32128_32256 : segment 32128 128 = true := by decide +kernel
theorem price32256_32384 : segment 32256 128 = true := by decide +kernel
theorem price32384_32512 : segment 32384 128 = true := by decide +kernel
theorem price32512_32640 : segment 32512 128 = true := by decide +kernel
theorem price32640_32768 : segment 32640 128 = true := by decide +kernel
theorem price28672_28928 : segment 28672 256 = true := join_segments (i := 28672) (a := 128) (b := 128) price28672_28800 price28800_28928
theorem price28928_29184 : segment 28928 256 = true := join_segments (i := 28928) (a := 128) (b := 128) price28928_29056 price29056_29184
theorem price29184_29440 : segment 29184 256 = true := join_segments (i := 29184) (a := 128) (b := 128) price29184_29312 price29312_29440
theorem price29440_29696 : segment 29440 256 = true := join_segments (i := 29440) (a := 128) (b := 128) price29440_29568 price29568_29696
theorem price29696_29952 : segment 29696 256 = true := join_segments (i := 29696) (a := 128) (b := 128) price29696_29824 price29824_29952
theorem price29952_30208 : segment 29952 256 = true := join_segments (i := 29952) (a := 128) (b := 128) price29952_30080 price30080_30208
theorem price30208_30464 : segment 30208 256 = true := join_segments (i := 30208) (a := 128) (b := 128) price30208_30336 price30336_30464
theorem price30464_30720 : segment 30464 256 = true := join_segments (i := 30464) (a := 128) (b := 128) price30464_30592 price30592_30720
theorem price30720_30976 : segment 30720 256 = true := join_segments (i := 30720) (a := 128) (b := 128) price30720_30848 price30848_30976
theorem price30976_31232 : segment 30976 256 = true := join_segments (i := 30976) (a := 128) (b := 128) price30976_31104 price31104_31232
theorem price31232_31488 : segment 31232 256 = true := join_segments (i := 31232) (a := 128) (b := 128) price31232_31360 price31360_31488
theorem price31488_31744 : segment 31488 256 = true := join_segments (i := 31488) (a := 128) (b := 128) price31488_31616 price31616_31744
theorem price31744_32000 : segment 31744 256 = true := join_segments (i := 31744) (a := 128) (b := 128) price31744_31872 price31872_32000
theorem price32000_32256 : segment 32000 256 = true := join_segments (i := 32000) (a := 128) (b := 128) price32000_32128 price32128_32256
theorem price32256_32512 : segment 32256 256 = true := join_segments (i := 32256) (a := 128) (b := 128) price32256_32384 price32384_32512
theorem price32512_32768 : segment 32512 256 = true := join_segments (i := 32512) (a := 128) (b := 128) price32512_32640 price32640_32768
theorem price28672_29184 : segment 28672 512 = true := join_segments (i := 28672) (a := 256) (b := 256) price28672_28928 price28928_29184
theorem price29184_29696 : segment 29184 512 = true := join_segments (i := 29184) (a := 256) (b := 256) price29184_29440 price29440_29696
theorem price29696_30208 : segment 29696 512 = true := join_segments (i := 29696) (a := 256) (b := 256) price29696_29952 price29952_30208
theorem price30208_30720 : segment 30208 512 = true := join_segments (i := 30208) (a := 256) (b := 256) price30208_30464 price30464_30720
theorem price30720_31232 : segment 30720 512 = true := join_segments (i := 30720) (a := 256) (b := 256) price30720_30976 price30976_31232
theorem price31232_31744 : segment 31232 512 = true := join_segments (i := 31232) (a := 256) (b := 256) price31232_31488 price31488_31744
theorem price31744_32256 : segment 31744 512 = true := join_segments (i := 31744) (a := 256) (b := 256) price31744_32000 price32000_32256
theorem price32256_32768 : segment 32256 512 = true := join_segments (i := 32256) (a := 256) (b := 256) price32256_32512 price32512_32768
theorem price28672_29696 : segment 28672 1024 = true := join_segments (i := 28672) (a := 512) (b := 512) price28672_29184 price29184_29696
theorem price29696_30720 : segment 29696 1024 = true := join_segments (i := 29696) (a := 512) (b := 512) price29696_30208 price30208_30720
theorem price30720_31744 : segment 30720 1024 = true := join_segments (i := 30720) (a := 512) (b := 512) price30720_31232 price31232_31744
theorem price31744_32768 : segment 31744 1024 = true := join_segments (i := 31744) (a := 512) (b := 512) price31744_32256 price32256_32768
theorem price28672_30720 : segment 28672 2048 = true := join_segments (i := 28672) (a := 1024) (b := 1024) price28672_29696 price29696_30720
theorem price30720_32768 : segment 30720 2048 = true := join_segments (i := 30720) (a := 1024) (b := 1024) price30720_31744 price31744_32768
theorem price28672_32768 : segment 28672 4096 = true := join_segments (i := 28672) (a := 2048) (b := 2048) price28672_30720 price30720_32768
end T22.Price.Dispatch
