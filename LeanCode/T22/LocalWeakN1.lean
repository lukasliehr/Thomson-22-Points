import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem r1_size : 125000000*cost r1 ≤ 2^56*280000*2000000^2 := by decide +kernel
theorem r1_eq : rs 280000 (ay yk) (ax xk) (ay zk) (kronVal h 3) (kronVal h 1) = kronVal r1 3 :=
  by decide +kernel

end T22.Weak.Model
