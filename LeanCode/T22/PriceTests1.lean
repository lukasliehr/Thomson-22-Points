import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast7 : Fast.verify' table7 = true := by decide +kernel
theorem width7 : sizes table7 = true := by decide +kernel
theorem fast8 : Fast.verify' table8 = true := by decide +kernel
theorem width8 : sizes table8 = true := by decide +kernel
theorem fast9 : Fast.verify' table9 = true := by decide +kernel
theorem width9 : sizes table9 = true := by decide +kernel
theorem fast10 : Fast.verify' table10 = true := by decide +kernel
theorem width10 : sizes table10 = true := by decide +kernel
theorem fast11 : Fast.verify' table11 = true := by decide +kernel
theorem width11 : sizes table11 = true := by decide +kernel
theorem fast12 : Fast.verify' table12 = true := by decide +kernel
theorem width12 : sizes table12 = true := by decide +kernel
theorem fast13 : Fast.verify' table13 = true := by decide +kernel
theorem width13 : sizes table13 = true := by decide +kernel
end T22.Price.Lanes
