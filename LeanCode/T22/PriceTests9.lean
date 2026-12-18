import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast63 : Fast.verify' table63 = true := by decide +kernel
theorem width63 : sizes table63 = true := by decide +kernel
theorem fast64 : Fast.verify' table64 = true := by decide +kernel
theorem width64 : sizes table64 = true := by decide +kernel
theorem fast65 : Fast.verify' table65 = true := by decide +kernel
theorem width65 : sizes table65 = true := by decide +kernel
theorem fast66 : Fast.verify' table66 = true := by decide +kernel
theorem width66 : sizes table66 = true := by decide +kernel
theorem fast67 : Fast.verify' table67 = true := by decide +kernel
theorem width67 : sizes table67 = true := by decide +kernel
theorem fast68 : Fast.verify' table68 = true := by decide +kernel
theorem width68 : sizes table68 = true := by decide +kernel
theorem fast69 : Fast.verify' table69 = true := by decide +kernel
theorem width69 : sizes table69 = true := by decide +kernel
end T22.Price.Lanes
