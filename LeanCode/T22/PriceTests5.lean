import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast35 : Fast.verify' table35 = true := by decide +kernel
theorem width35 : sizes table35 = true := by decide +kernel
theorem fast36 : Fast.verify' table36 = true := by decide +kernel
theorem width36 : sizes table36 = true := by decide +kernel
theorem fast37 : Fast.verify' table37 = true := by decide +kernel
theorem width37 : sizes table37 = true := by decide +kernel
theorem fast38 : Fast.verify' table38 = true := by decide +kernel
theorem width38 : sizes table38 = true := by decide +kernel
theorem fast39 : Fast.verify' table39 = true := by decide +kernel
theorem width39 : sizes table39 = true := by decide +kernel
theorem fast40 : Fast.verify' table40 = true := by decide +kernel
theorem width40 : sizes table40 = true := by decide +kernel
theorem fast41 : Fast.verify' table41 = true := by decide +kernel
theorem width41 : sizes table41 = true := by decide +kernel
end T22.Price.Lanes
