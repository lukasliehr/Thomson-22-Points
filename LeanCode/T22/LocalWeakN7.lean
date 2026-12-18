import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem b1_size : 25000000*cost b1 ≤ 2^56*280000 := by decide +kernel
theorem b1_eq : xs 280000 (kronVal h 3) (kronVal f 1) = kronVal b1 3 :=
  by decide +kernel

end T22.Weak.Model
