import T22.LocalBoostKernel

namespace T22.Boost
set_option maxRecDepth 32768
set_option maxHeartbeats 80000000
theorem rough_check : grid (pairOk false) 22 = true := by decide +kernel
theorem fine_check : grid (pairOk true) 22 = true := by decide +kernel
theorem coarse_entries : grid coarseOk 66 = true := by decide +kernel
theorem fine_entries : grid fineOk 66 = true := by decide +kernel
end T22.Boost
