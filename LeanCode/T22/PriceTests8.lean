import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast56 : Fast.verify' table56 = true := by decide +kernel
theorem width56 : sizes table56 = true := by decide +kernel
theorem fast57 : Fast.verify' table57 = true := by decide +kernel
theorem width57 : sizes table57 = true := by decide +kernel
theorem fast58 : Fast.verify' table58 = true := by decide +kernel
theorem width58 : sizes table58 = true := by decide +kernel
theorem fast59 : Fast.verify' table59 = true := by decide +kernel
theorem width59 : sizes table59 = true := by decide +kernel
theorem fast60 : Fast.verify' table60 = true := by decide +kernel
theorem width60 : sizes table60 = true := by decide +kernel
theorem fast61 : Fast.verify' table61 = true := by decide +kernel
theorem width61 : sizes table61 = true := by decide +kernel
theorem fast62 : Fast.verify' table62 = true := by decide +kernel
theorem width62 : sizes table62 = true := by decide +kernel
end T22.Price.Lanes
