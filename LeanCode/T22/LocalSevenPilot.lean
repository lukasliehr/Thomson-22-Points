import T22.LocalSevenKernel
namespace T22.Seven
set_option maxRecDepth 70000
set_option maxHeartbeats 50000000
set_option Elab.async false
theorem n0 : row false false Data.Hn 0 = true := by decide +kernel
theorem r0 : row false true Data.Hr 0 = true := by decide +kernel
theorem w0 : row true true Data.Hw 0 = true := by decide +kernel
end T22.Seven
