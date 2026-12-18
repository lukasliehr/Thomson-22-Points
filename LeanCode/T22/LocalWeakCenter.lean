import T22.LocalWeakAnchor
import T22.LocalWeakChain
import T22.LocalWeakData

namespace T22.Weak.Model
open T22.Strong.Model Moment.Theta Finset
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option Elab.async false

def atZero (t : Tensor) : ℤ :=
  let m := t.degree+1
  sumZ (fun k => (sumZ (fun j => (sumZ (fun i =>
     getRow t j k i * tv 0 false i) (m-k-j)) * tv 0 false j) (m-k)) * tv 0 false k) m

theorem zero_eq (t : Tensor) : atZero t = t.val 3 0 0 0 := by
  simp only [atZero,Tensor.val,sumZ_eq,Int.cast_id,show (3==0) = false from rfl,
    show (3==1) = false from rfl,show (3==2) = false from rfl,tv_eq]
  refine sum_congr rfl fun k hk => congrArg (· * _) ?_
  refine sum_congr rfl fun j hj => congrArg (· * _) ?_
  exact sum_congr rfl fun i hi => congrArg (· * _) (row_eq t j k i (mem_range.mp hi))

theorem center_value {t : Tensor} {n : ℤ} (e : atZero t = n) :
    series t 0.404989 0.655 0.655 = (n:ℝ)/2^56 :=
  have h₁ : weak 0.404989 = 0 := by norm_num [weak]
  have h₂ : rim 0.655 = 0 := by norm_num [rim]
  have ev := congrArg (Int.castRingHom ℝ) ((zero_eq t).symm.trans e)
  by simpa only [series,h₁,h₂,Tensor.map_val,map_zero,Int.coe_castRingHom]
       using congrArg (· / 2^56) ev

theorem g_zero : atZero g = 116222066969054742 := by decide +kernel
theorem f_zero : atZero f = 70000293907626360 := by decide +kernel
theorem h_zero : atZero h = 126312931289889594 := by decide +kernel

theorem g_center :
    |series g 0.404989 0.655 0.655 - Strong.angle 0.404989 0.655 0.655| ≤ 1/100000000 :=
  by rw [center_value g_zero]
     norm_num
     exact abs_le.mpr ⟨by linarith only [g_bounds.2],by linarith only [g_bounds.1]⟩

theorem f_center :
    |series f 0.404989 0.655 0.655 - Strong.angle 0.655 0.404989 0.655| ≤ 1/100000000 :=
  by rw [center_value f_zero]
     norm_num
     exact abs_le.mpr ⟨by linarith only [f_bounds.2],by linarith only [f_bounds.1]⟩

theorem h_center :
    |Real.sqrt (D 0.404989 0.655 0.655) * series h 0.404989 0.655 0.655 - 1| ≤ 1/1000000000 :=
  have ha : 0.57046886096 ≤ Real.sqrt (D 0.404989 0.655 0.655) :=
    Real.le_sqrt_of_sq_le (by norm_num [D])
  have hb : Real.sqrt (D 0.404989 0.655 0.655) ≤ 0.57046886097 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [D]⟩
  by
    rw [center_value h_zero]
    push_cast
    exact abs_le.mpr ⟨by linarith only [ha],by linarith only [hb]⟩

end
end T22.Weak.Model
