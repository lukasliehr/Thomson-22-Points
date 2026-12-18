import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast28 : Fast.verify' table28 = true := by decide +kernel
theorem width28 : sizes table28 = true := by decide +kernel
theorem fast29 : Fast.verify' table29 = true := by decide +kernel
theorem width29 : sizes table29 = true := by decide +kernel
theorem fast30 : Fast.verify' table30 = true := by decide +kernel
theorem width30 : sizes table30 = true := by decide +kernel
theorem fast31 : Fast.verify' table31 = true := by decide +kernel
theorem width31 : sizes table31 = true := by decide +kernel
theorem fast32 : Fast.verify' table32 = true := by decide +kernel
theorem width32 : sizes table32 = true := by decide +kernel
theorem fast33 : Fast.verify' table33 = true := by decide +kernel
theorem width33 : sizes table33 = true := by decide +kernel
theorem fast34 : Fast.verify' table34 = true := by decide +kernel
theorem width34 : sizes table34 = true := by decide +kernel
end T22.Price.Lanes
