import T22.ForcePlainRadius
namespace T22.ForcePlain
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
theorem inv0 : passed (loBits 0) (invCode 0 false) = true := by decide +kernel
theorem rad0 : passed (bits435 0) (radialCode w435 0) = true := by decide +kernel
end T22.ForcePlain
