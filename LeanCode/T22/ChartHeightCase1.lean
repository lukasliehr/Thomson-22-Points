import T22.ChartHeightKernel

namespace T22.Price.Chart.Fit.Height
set_option maxRecDepth 65000
set_option maxHeartbeats 45000000
set_option Elab.async false
theorem size1 : checks 1 := by decide +kernel
theorem exact1 : ok 1 := by decide +kernel
end T22.Price.Chart.Fit.Height
