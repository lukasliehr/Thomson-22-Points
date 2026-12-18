import T22.ChartHeightKernel

namespace T22.Price.Chart.Fit.Height
set_option maxRecDepth 65000
set_option maxHeartbeats 45000000
set_option Elab.async false
theorem size2 : checks 2 := by decide +kernel
theorem exact2 : ok 2 := by decide +kernel
end T22.Price.Chart.Fit.Height
