import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast21 : Fast.verify' table21 = true := by decide +kernel
theorem width21 : sizes table21 = true := by decide +kernel
theorem fast22 : Fast.verify' table22 = true := by decide +kernel
theorem width22 : sizes table22 = true := by decide +kernel
theorem fast23 : Fast.verify' table23 = true := by decide +kernel
theorem width23 : sizes table23 = true := by decide +kernel
theorem fast24 : Fast.verify' table24 = true := by decide +kernel
theorem width24 : sizes table24 = true := by decide +kernel
theorem fast25 : Fast.verify' table25 = true := by decide +kernel
theorem width25 : sizes table25 = true := by decide +kernel
theorem fast26 : Fast.verify' table26 = true := by decide +kernel
theorem width26 : sizes table26 = true := by decide +kernel
theorem fast27 : Fast.verify' table27 = true := by decide +kernel
theorem width27 : sizes table27 = true := by decide +kernel
end T22.Price.Lanes
