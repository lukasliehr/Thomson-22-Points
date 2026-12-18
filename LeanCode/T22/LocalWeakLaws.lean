import T22.LocalWeakDet
import T22.LocalWeakRaw
import T22.LocalAngleProof
import T22.LocalWeakN1
import T22.LocalWeakN2
import T22.LocalWeakN3
import T22.LocalWeakN4
import T22.LocalWeakN5
import T22.LocalWeakN6
import T22.LocalWeakN7
import T22.LocalWeakN8
import T22.LocalWeakN9
import T22.LocalWeakN10

namespace T22.Weak.Model
open T22.Strong.Model MvPolynomial CAP.Wsos
noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem e0_point (u v w : ℝ) :
    xs 140022 (h.val 3 u v w) (g.val 0 u v w) = e0.val 3 u v w :=
  have hr : cost e0 ≤ 2^92 := by have hh := e0_size; omega
  have hp : xs 140022 (h.val 3 (X 0:Poly) (X 1) (X 2)) (g.val 0 (X 0:Poly) (X 1) (X 2)) = e0.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_xs wx (small h_size (by decide) 3) (small g_size (by decide) 0)) (remainder hr (by decide)) (by
      simp only [map_xs,map_ofNat,lift_kron]
      exact e0_eq)
  by simpa only [map_xs,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem e1_point (u v w : ℝ) :
    ys 280000 (ax u) (ay v) (ay w) (h.val 3 u v w) (g.val 1 u v w) = e1.val 3 u v w :=
  have hr : cost e1 ≤ 2^92 := by have hh := e1_size; omega
  have hp : ys 280000 (ax (X 0)) (ay (X 1)) (ay (X 2)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (g.val 1 (X 0:Poly) (X 1) (X 2)) = e1.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_ys wy (cx 0) (cy 1) (cy 2) (small h_size (by decide) 3) (small g_size (by decide) 1)) (remainder hr (by decide)) (by
      simp only [map_ys,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact e1_eq)
  by simpa only [map_ys,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem e2_point (u v w : ℝ) :
    ys 280000 (ax u) (ay w) (ay v) (h.val 3 u v w) (g.val 2 u v w) = e2.val 3 u v w :=
  have hr : cost e2 ≤ 2^92 := by have hh := e2_size; omega
  have hp : ys 280000 (ax (X 0)) (ay (X 2)) (ay (X 1)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (g.val 2 (X 0:Poly) (X 1) (X 2)) = e2.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_ys wy (cx 0) (cy 2) (cy 1) (small h_size (by decide) 3) (small g_size (by decide) 2)) (remainder hr (by decide)) (by
      simp only [map_ys,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact e2_eq)
  by simpa only [map_ys,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem b0_point (u v w : ℝ) :
    ys 140022 (ay v) (ax u) (ay w) (h.val 3 u v w) (f.val 0 u v w) = b0.val 3 u v w :=
  have hr : cost b0 ≤ 2^92 := by have hh := b0_size; omega
  have hp : ys 140022 (ay (X 1)) (ax (X 0)) (ay (X 2)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (f.val 0 (X 0:Poly) (X 1) (X 2)) = b0.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_ys wx (cy 1) (cx 0) (cy 2) (small h_size (by decide) 3) (small f_size (by decide) 0)) (remainder hr (by decide)) (by
      simp only [map_ys,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact b0_eq)
  by simpa only [map_ys,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem b1_point (u v w : ℝ) :
    xs 280000 (h.val 3 u v w) (f.val 1 u v w) = b1.val 3 u v w :=
  have hr : cost b1 ≤ 2^92 := by have hh := b1_size; omega
  have hp : xs 280000 (h.val 3 (X 0:Poly) (X 1) (X 2)) (f.val 1 (X 0:Poly) (X 1) (X 2)) = b1.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_xs wy (small h_size (by decide) 3) (small f_size (by decide) 1)) (remainder hr (by decide)) (by
      simp only [map_xs,map_ofNat,lift_kron]
      exact b1_eq)
  by simpa only [map_xs,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem b2_point (u v w : ℝ) :
    ys 280000 (ay v) (ay w) (ax u) (h.val 3 u v w) (f.val 2 u v w) = b2.val 3 u v w :=
  have hr : cost b2 ≤ 2^92 := by have hh := b2_size; omega
  have hp : ys 280000 (ay (X 1)) (ay (X 2)) (ax (X 0)) (h.val 3 (X 0:Poly) (X 1) (X 2)) (f.val 2 (X 0:Poly) (X 1) (X 2)) = b2.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (bd_ys wy (cy 1) (cy 2) (cx 0) (small h_size (by decide) 3) (small f_size (by decide) 2)) (remainder hr (by decide)) (by
      simp only [map_ys,map_ax,map_ay,map_ofNat,lift_kron,at_x,at_y,at_z]
      exact b2_eq)
  by simpa only [map_ys,map_ax,map_ay,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem change0_point (u v w : ℝ) :
    g.val 3 u v w - 16*raw false u v w = change0.val 3 u v w :=
  have hr : cost change0 ≤ 2^92 := by have hh := change0_size; omega
  have hp : g.val 3 (X 0:Poly) (X 1) (X 2) - 16*raw false (X 0:Poly) (X 1) (X 2) = change0.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (((small g_size (by decide) 3).sub (c16.mul (bd_table false))).mono (by decide) (by decide)) (remainder hr (by decide)) (by
      simp only [map_sub,map_mul,map_ofNat,lift_kron,lift_table]
      exact change0_eq)
  by simpa only [map_sub,map_mul,map_table,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

theorem change1_point (u v w : ℝ) :
    f.val 3 u v w - 16*raw true u v w = change1.val 3 u v w :=
  have hr : cost change1 ≤ 2^92 := by have hh := change1_size; omega
  have hp : f.val 3 (X 0:Poly) (X 1) (X 2) - 16*raw true (X 0:Poly) (X 1) (X 2) = change1.val 3 (X 0:Poly) (X 1) (X 2) :=
    recover (((small f_size (by decide) 3).sub (c16.mul (bd_table true))).mono (by decide) (by decide)) (remainder hr (by decide)) (by
      simp only [map_sub,map_mul,map_ofNat,lift_kron,lift_table]
      exact change1_eq)
  by simpa only [map_sub,map_mul,map_table,Tensor.map_val,map_ofNat,sample0,sample1,sample2]
       using congrArg (sample u v w) hp

end
end T22.Weak.Model
