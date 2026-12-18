import T22.LocalWeakRaw
import T22.LocalAngleProof
import T22.LocalWeakN1
import T22.LocalWeakN2

namespace T22.Weak.Model
open T22.Strong.Model MvPolynomial CAP.Wsos
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem r0_point (u v w : ℝ) :
    rs 140022 (ax u) (ay v) (ay w) (h.val 3 u v w) (h.val 0 u v w) = r0.val 3 u v w :=
  have hr : cost r0 ≤ 2^92 := by have hh := r0_size; omega
  have hp : rs 140022 (ax (X 0)) (ay (X 1)) (ay (X 2)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (h.val 0 (X 0:Poly) (X 1) (X 2)) = r0.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_rs wx (cx 0) (cy 1) (cy 2) (small h_size (by decide) 3) (small h_size (by decide) 0)) (remainder hr (by decide)) (by
      simp only [map_rs,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact r0_eq)
  by simpa only [map_rs,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem r1_point (u v w : ℝ) :
    rs 280000 (ay v) (ax u) (ay w) (h.val 3 u v w) (h.val 1 u v w) = r1.val 3 u v w :=
  have hr : cost r1 ≤ 2^92 := by have hh := r1_size; omega
  have hp : rs 280000 (ay (X 1)) (ax (X 0)) (ay (X 2)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (h.val 1 (X 0:Poly) (X 1) (X 2)) = r1.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_rs wy (cy 1) (cx 0) (cy 2) (small h_size (by decide) 3) (small h_size (by decide) 1)) (remainder hr (by decide)) (by
      simp only [map_rs,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact r1_eq)
  by simpa only [map_rs,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem r2_point (u v w : ℝ) :
    rs 280000 (ay w) (ay v) (ax u) (h.val 3 u v w) (h.val 2 u v w) = r2.val 3 u v w :=
  have hr : cost r2 ≤ 2^92 := by have hh := r2_size; omega
  have hp : rs 280000 (ay (X 2)) (ay (X 1)) (ax (X 0)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (h.val 2 (X 0:Poly) (X 1) (X 2)) = r2.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_rs wy (cy 2) (cy 1) (cx 0) (small h_size (by decide) 3) (small h_size (by decide) 2)) (remainder hr (by decide)) (by
      simp only [map_rs,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact r2_eq)
  by simpa only [map_rs,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

end
end T22.Weak.Model
