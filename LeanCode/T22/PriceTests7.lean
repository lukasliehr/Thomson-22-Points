import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast49 : Fast.verify' table49 = true := by decide +kernel
theorem width49 : sizes table49 = true := by decide +kernel
theorem fast50 : Fast.verify' table50 = true := by decide +kernel
theorem width50 : sizes table50 = true := by decide +kernel
theorem fast51 : Fast.verify' table51 = true := by decide +kernel
theorem width51 : sizes table51 = true := by decide +kernel
theorem fast52 : Fast.verify' table52 = true := by decide +kernel
theorem width52 : sizes table52 = true := by decide +kernel
theorem fast53 : Fast.verify' table53 = true := by decide +kernel
theorem width53 : sizes table53 = true := by decide +kernel
theorem fast54 : Fast.verify' table54 = true := by decide +kernel
theorem width54 : sizes table54 = true := by decide +kernel
theorem fast55 : Fast.verify' table55 = true := by decide +kernel
theorem width55 : sizes table55 = true := by decide +kernel
end T22.Price.Lanes
