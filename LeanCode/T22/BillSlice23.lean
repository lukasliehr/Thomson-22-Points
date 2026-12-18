import T22.BillProof

namespace T22.Price.Dispatch
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
theorem price94208_94336 : segment 94208 128 = true := by decide +kernel
theorem price94336_94464 : segment 94336 128 = true := by decide +kernel
theorem price94464_94592 : segment 94464 128 = true := by decide +kernel
theorem price94592_94720 : segment 94592 128 = true := by decide +kernel
theorem price94720_94848 : segment 94720 128 = true := by decide +kernel
theorem price94848_94976 : segment 94848 128 = true := by decide +kernel
theorem price94976_95104 : segment 94976 128 = true := by decide +kernel
theorem price95104_95232 : segment 95104 128 = true := by decide +kernel
theorem price95232_95360 : segment 95232 128 = true := by decide +kernel
theorem price95360_95488 : segment 95360 128 = true := by decide +kernel
theorem price95488_95616 : segment 95488 128 = true := by decide +kernel
theorem price95616_95744 : segment 95616 128 = true := by decide +kernel
theorem price95744_95872 : segment 95744 128 = true := by decide +kernel
theorem price95872_96000 : segment 95872 128 = true := by decide +kernel
theorem price96000_96128 : segment 96000 128 = true := by decide +kernel
theorem price96128_96256 : segment 96128 128 = true := by decide +kernel
theorem price96256_96384 : segment 96256 128 = true := by decide +kernel
theorem price96384_96512 : segment 96384 128 = true := by decide +kernel
theorem price96512_96640 : segment 96512 128 = true := by decide +kernel
theorem price96640_96768 : segment 96640 128 = true := by decide +kernel
theorem price96768_96896 : segment 96768 128 = true := by decide +kernel
theorem price96896_97024 : segment 96896 128 = true := by decide +kernel
theorem price97024_97152 : segment 97024 128 = true := by decide +kernel
theorem price97152_97280 : segment 97152 128 = true := by decide +kernel
theorem price97280_97408 : segment 97280 128 = true := by decide +kernel
theorem price97408_97536 : segment 97408 128 = true := by decide +kernel
theorem price97536_97664 : segment 97536 128 = true := by decide +kernel
theorem price97664_97792 : segment 97664 128 = true := by decide +kernel
theorem price97792_97920 : segment 97792 128 = true := by decide +kernel
theorem price97920_98048 : segment 97920 128 = true := by decide +kernel
theorem price98048_98176 : segment 98048 128 = true := by decide +kernel
theorem price98176_98282 : segment 98176 106 = true := by decide +kernel
theorem price94208_94464 : segment 94208 256 = true := join_segments (i := 94208) (a := 128) (b := 128) price94208_94336 price94336_94464
theorem price94464_94720 : segment 94464 256 = true := join_segments (i := 94464) (a := 128) (b := 128) price94464_94592 price94592_94720
theorem price94720_94976 : segment 94720 256 = true := join_segments (i := 94720) (a := 128) (b := 128) price94720_94848 price94848_94976
theorem price94976_95232 : segment 94976 256 = true := join_segments (i := 94976) (a := 128) (b := 128) price94976_95104 price95104_95232
theorem price95232_95488 : segment 95232 256 = true := join_segments (i := 95232) (a := 128) (b := 128) price95232_95360 price95360_95488
theorem price95488_95744 : segment 95488 256 = true := join_segments (i := 95488) (a := 128) (b := 128) price95488_95616 price95616_95744
theorem price95744_96000 : segment 95744 256 = true := join_segments (i := 95744) (a := 128) (b := 128) price95744_95872 price95872_96000
theorem price96000_96256 : segment 96000 256 = true := join_segments (i := 96000) (a := 128) (b := 128) price96000_96128 price96128_96256
theorem price96256_96512 : segment 96256 256 = true := join_segments (i := 96256) (a := 128) (b := 128) price96256_96384 price96384_96512
theorem price96512_96768 : segment 96512 256 = true := join_segments (i := 96512) (a := 128) (b := 128) price96512_96640 price96640_96768
theorem price96768_97024 : segment 96768 256 = true := join_segments (i := 96768) (a := 128) (b := 128) price96768_96896 price96896_97024
theorem price97024_97280 : segment 97024 256 = true := join_segments (i := 97024) (a := 128) (b := 128) price97024_97152 price97152_97280
theorem price97280_97536 : segment 97280 256 = true := join_segments (i := 97280) (a := 128) (b := 128) price97280_97408 price97408_97536
theorem price97536_97792 : segment 97536 256 = true := join_segments (i := 97536) (a := 128) (b := 128) price97536_97664 price97664_97792
theorem price97792_98048 : segment 97792 256 = true := join_segments (i := 97792) (a := 128) (b := 128) price97792_97920 price97920_98048
theorem price98048_98282 : segment 98048 234 = true := join_segments (i := 98048) (a := 128) (b := 106) price98048_98176 price98176_98282
theorem price94208_94720 : segment 94208 512 = true := join_segments (i := 94208) (a := 256) (b := 256) price94208_94464 price94464_94720
theorem price94720_95232 : segment 94720 512 = true := join_segments (i := 94720) (a := 256) (b := 256) price94720_94976 price94976_95232
theorem price95232_95744 : segment 95232 512 = true := join_segments (i := 95232) (a := 256) (b := 256) price95232_95488 price95488_95744
theorem price95744_96256 : segment 95744 512 = true := join_segments (i := 95744) (a := 256) (b := 256) price95744_96000 price96000_96256
theorem price96256_96768 : segment 96256 512 = true := join_segments (i := 96256) (a := 256) (b := 256) price96256_96512 price96512_96768
theorem price96768_97280 : segment 96768 512 = true := join_segments (i := 96768) (a := 256) (b := 256) price96768_97024 price97024_97280
theorem price97280_97792 : segment 97280 512 = true := join_segments (i := 97280) (a := 256) (b := 256) price97280_97536 price97536_97792
theorem price97792_98282 : segment 97792 490 = true := join_segments (i := 97792) (a := 256) (b := 234) price97792_98048 price98048_98282
theorem price94208_95232 : segment 94208 1024 = true := join_segments (i := 94208) (a := 512) (b := 512) price94208_94720 price94720_95232
theorem price95232_96256 : segment 95232 1024 = true := join_segments (i := 95232) (a := 512) (b := 512) price95232_95744 price95744_96256
theorem price96256_97280 : segment 96256 1024 = true := join_segments (i := 96256) (a := 512) (b := 512) price96256_96768 price96768_97280
theorem price97280_98282 : segment 97280 1002 = true := join_segments (i := 97280) (a := 512) (b := 490) price97280_97792 price97792_98282
theorem price94208_96256 : segment 94208 2048 = true := join_segments (i := 94208) (a := 1024) (b := 1024) price94208_95232 price95232_96256
theorem price96256_98282 : segment 96256 2026 = true := join_segments (i := 96256) (a := 1024) (b := 1002) price96256_97280 price97280_98282
theorem price94208_98282 : segment 94208 4074 = true := join_segments (i := 94208) (a := 2048) (b := 2026) price94208_96256 price96256_98282
end T22.Price.Dispatch
