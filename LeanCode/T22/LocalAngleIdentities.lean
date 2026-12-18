import T22.LocalAngleProof
namespace T22.Strong.Model
open MvPolynomial CAP.Wsos
noncomputable section

set_option maxHeartbeats 900000

theorem apply_raw : ev layout (rawModel (X 0:Poly) (X 1) (X 2)) = rawCalc x0 y0 z0 := by
  rw [map_raw,rawCalc_eq,ev0,ev1,ev2]

theorem apply_aff0 : ev layout (aff (X 0:Poly)) = aff x0 := by rw [map_aff,ev0]
theorem apply_aff1 : ev layout (aff (X 1:Poly)) = aff y0 := by rw [map_aff,ev1]
theorem apply_aff2 : ev layout (aff (X 2:Poly)) = aff z0 := by rw [map_aff,ev2]

theorem d0_point (u v w : ℝ) :
    dEq (aff u) (aff v) (aff w) (h.val 3 u v w) (h.val 0 u v w) = r0.val 3 u v w :=
  have hr : r0.cost ≤ 2^86 := by have hh := r0_size; omega
  have hp : dEq (aff (X 0)) (aff (X 1)) (aff (X 2)) (h.val 3 (X 0) (X 1) (X 2)) (h.val 0 (X 0) (X 1) (X 2)) = r0.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (bd_dEq (coord 0) (coord 1) (coord 2) (h_small 3) (h_small 0)) (small_rem hr (by decide)) (by
      simpa only [map_dEq,apply_kron,apply_aff0,apply_aff1,apply_aff2] using! d0_eq)
  by simpa only [map_dEq,Tensor.map_val,map_aff,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

theorem d1_point (u v w : ℝ) :
    dEq (aff v) (aff u) (aff w) (h.val 3 u v w) (h.val 1 u v w) = r1.val 3 u v w :=
  have hr : r1.cost ≤ 2^86 := by have hh := r1_size; omega
  have hp : dEq (aff (X 1)) (aff (X 0)) (aff (X 2)) (h.val 3 (X 0) (X 1) (X 2)) (h.val 1 (X 0) (X 1) (X 2)) = r1.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (bd_dEq (coord 1) (coord 0) (coord 2) (h_small 3) (h_small 1)) (small_rem hr (by decide)) (by
      simpa only [map_dEq,apply_kron,apply_aff0,apply_aff1,apply_aff2] using! d1_eq)
  by simpa only [map_dEq,Tensor.map_val,map_aff,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

theorem d2_point (u v w : ℝ) :
    dEq (aff w) (aff v) (aff u) (h.val 3 u v w) (h.val 2 u v w) = r2.val 3 u v w :=
  have hr : r2.cost ≤ 2^86 := by have hh := r2_size; omega
  have hp : dEq (aff (X 2)) (aff (X 1)) (aff (X 0)) (h.val 3 (X 0) (X 1) (X 2)) (h.val 2 (X 0) (X 1) (X 2)) = r2.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (bd_dEq (coord 2) (coord 1) (coord 0) (h_small 3) (h_small 2)) (small_rem hr (by decide)) (by
      simpa only [map_dEq,apply_kron,apply_aff0,apply_aff1,apply_aff2] using! d2_eq)
  by simpa only [map_dEq,Tensor.map_val,map_aff,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

theorem x_point (u v w : ℝ) :
    xEq (h.val 3 u v w) (g.val 0 u v w) = e0.val 3 u v w :=
  have hr : e0.cost ≤ 2^86 := by have hh := e0_size; omega
  have hp : xEq (h.val 3 (X 0) (X 1) (X 2)) (g.val 0 (X 0) (X 1) (X 2)) = e0.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (bd_xEq (h_small 3) (g_small 0)) (small_rem hr (by decide)) (by
      simpa only [map_xEq,apply_kron] using! x_eq)
  by simpa only [map_xEq,Tensor.map_val,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

theorem y_point (u v w : ℝ) :
    yEq (aff u) (aff v) (aff w) (h.val 3 u v w) (g.val 1 u v w) = e1.val 3 u v w :=
  have hr : e1.cost ≤ 2^86 := by have hh := e1_size; omega
  have hp : yEq (aff (X 0)) (aff (X 1)) (aff (X 2)) (h.val 3 (X 0) (X 1) (X 2)) (g.val 1 (X 0) (X 1) (X 2)) = e1.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (bd_yEq (coord 0) (coord 1) (coord 2) (h_small 3) (g_small 1)) (small_rem hr (by decide)) (by
      simpa only [map_yEq,apply_kron,apply_aff0,apply_aff1,apply_aff2] using! y_eq)
  by simpa only [map_yEq,Tensor.map_val,map_aff,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

theorem z_point (u v w : ℝ) :
    yEq (aff u) (aff w) (aff v) (h.val 3 u v w) (g.val 2 u v w) = e2.val 3 u v w :=
  have hr : e2.cost ≤ 2^86 := by have hh := e2_size; omega
  have hp : yEq (aff (X 0)) (aff (X 2)) (aff (X 1)) (h.val 3 (X 0) (X 1) (X 2)) (g.val 2 (X 0) (X 1) (X 2)) = e2.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (bd_yEq (coord 0) (coord 2) (coord 1) (h_small 3) (g_small 2)) (small_rem hr (by decide)) (by
      simpa only [map_yEq,apply_kron,apply_aff0,apply_aff1,apply_aff2] using! z_eq)
  by simpa only [map_yEq,Tensor.map_val,map_aff,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

theorem off_point (u v w : ℝ) :
    g.val 3 u v w - 4*rawModel u v w = change.val 3 u v w :=
  have hr : change.cost ≤ 2^86 := by have hh := change_size; omega
  have hp : g.val 3 (X 0) (X 1) (X 2) - 4*rawModel (X 0) (X 1) (X 2) = change.val 3 (X 0:Poly) (X 1) (X 2) :=
    lift_eq (((g_small 3).sub (b4.mul bd_raw)).mono (by decide) (by decide)) (small_rem hr (by decide)) (by
      simp only [map_sub,map_mul,map_ofNat,apply_raw,apply_kron]; exact off_eq)
  by simpa only [map_sub,map_mul,map_ofNat,map_raw,Tensor.map_val,sample0,sample1,sample2]
    using congrArg (sample u v w) hp

end
end T22.Strong.Model
