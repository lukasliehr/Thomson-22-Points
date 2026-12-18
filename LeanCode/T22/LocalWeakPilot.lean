import Mathlib.Algebra.Ring.Int.Defs
import T22.LocalWeakData
import T22.LocalWeakKernel
namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem h_size : cost h ≤ 2^59 := by decide +kernel
theorem r0_size : 125000000*cost r0 ≤ 2^56*140022*2000000^2 := by decide +kernel
theorem r0_eq : rs 140022 (ax xk) (ay yk) (ay zk) (kronVal h 3) (kronVal h 0) = kronVal r0 3 :=
  by decide +kernel
end T22.Weak.Model
