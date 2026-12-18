import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast14 : Fast.verify' table14 = true := by decide +kernel
theorem width14 : sizes table14 = true := by decide +kernel
theorem fast15 : Fast.verify' table15 = true := by decide +kernel
theorem width15 : sizes table15 = true := by decide +kernel
theorem fast16 : Fast.verify' table16 = true := by decide +kernel
theorem width16 : sizes table16 = true := by decide +kernel
theorem fast17 : Fast.verify' table17 = true := by decide +kernel
theorem width17 : sizes table17 = true := by decide +kernel
theorem fast18 : Fast.verify' table18 = true := by decide +kernel
theorem width18 : sizes table18 = true := by decide +kernel
theorem fast19 : Fast.verify' table19 = true := by decide +kernel
theorem width19 : sizes table19 = true := by decide +kernel
theorem fast20 : Fast.verify' table20 = true := by decide +kernel
theorem width20 : sizes table20 = true := by decide +kernel
end T22.Price.Lanes
