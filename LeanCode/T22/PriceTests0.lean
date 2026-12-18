import T22.PriceData
import T22.PriceFast

namespace T22.Price.Lanes
set_option maxRecDepth 8000
set_option maxHeartbeats 25000000
theorem fast0 : Fast.verify' table0 = true := by decide +kernel
theorem width0 : sizes table0 = true := by decide +kernel
theorem fast1 : Fast.verify' table1 = true := by decide +kernel
theorem width1 : sizes table1 = true := by decide +kernel
theorem fast2 : Fast.verify' table2 = true := by decide +kernel
theorem width2 : sizes table2 = true := by decide +kernel
theorem fast3 : Fast.verify' table3 = true := by decide +kernel
theorem width3 : sizes table3 = true := by decide +kernel
theorem fast4 : Fast.verify' table4 = true := by decide +kernel
theorem width4 : sizes table4 = true := by decide +kernel
theorem fast5 : Fast.verify' table5 = true := by decide +kernel
theorem width5 : sizes table5 = true := by decide +kernel
theorem fast6 : Fast.verify' table6 = true := by decide +kernel
theorem width6 : sizes table6 = true := by decide +kernel
end T22.Price.Lanes
