import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast42 : Fast.verify' table42 = true := by decide +kernel
theorem width42 : sizes table42 = true := by decide +kernel
theorem fast43 : Fast.verify' table43 = true := by decide +kernel
theorem width43 : sizes table43 = true := by decide +kernel
theorem fast44 : Fast.verify' table44 = true := by decide +kernel
theorem width44 : sizes table44 = true := by decide +kernel
theorem fast45 : Fast.verify' table45 = true := by decide +kernel
theorem width45 : sizes table45 = true := by decide +kernel
theorem fast46 : Fast.verify' table46 = true := by decide +kernel
theorem width46 : sizes table46 = true := by decide +kernel
theorem fast47 : Fast.verify' table47 = true := by decide +kernel
theorem width47 : sizes table47 = true := by decide +kernel
theorem fast48 : Fast.verify' table48 = true := by decide +kernel
theorem width48 : sizes table48 = true := by decide +kernel
end T22.Price.Lanes
