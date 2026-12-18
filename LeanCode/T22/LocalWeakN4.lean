import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem e1_size : 25000000*cost e1 ≤ 2^56*280000*2000000^2 := by decide +kernel
theorem e1_eq : ys 280000 (ax xk) (ay yk) (ay zk) (kronVal h 3) (kronVal g 1) = kronVal e1 3 :=
  by decide +kernel

end T22.Weak.Model
