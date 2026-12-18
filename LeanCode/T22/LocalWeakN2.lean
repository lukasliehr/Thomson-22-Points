import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem r2_size : 125000000*cost r2 ≤ 2^56*280000*2000000^2 := by decide +kernel
theorem r2_eq : rs 280000 (ay zk) (ay yk) (ax xk) (kronVal h 3) (kronVal h 2) = kronVal r2 3 :=
  by decide +kernel

end T22.Weak.Model
