import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem e2_size : 25000000*cost e2 ≤ 2^56*280000*2000000^2 := by decide +kernel
theorem e2_eq : ys 280000 (ax xk) (ay zk) (ay yk) (kronVal h 3) (kronVal g 2) = kronVal e2 3 :=
  by decide +kernel

end T22.Weak.Model
