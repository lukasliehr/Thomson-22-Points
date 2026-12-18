import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem f_size : cost f ≤ 2^59 := by decide +kernel
theorem b0_size : 25000000*cost b0 ≤ 2^56*140022*2000000^2 := by decide +kernel
theorem b0_eq : ys 140022 (ay yk) (ax xk) (ay zk) (kronVal h 3) (kronVal f 0) = kronVal b0 3 :=
  by decide +kernel

end T22.Weak.Model
