import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem b2_size : 25000000*cost b2 ≤ 2^56*280000*2000000^2 := by decide +kernel
theorem b2_eq : ys 280000 (ay yk) (ay zk) (ax xk) (kronVal h 3) (kronVal f 2) = kronVal b2 3 :=
  by decide +kernel

end T22.Weak.Model
