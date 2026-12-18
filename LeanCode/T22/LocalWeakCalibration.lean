import T22.LocalWeakCenter
import T22.LocalWeakDet

/-! The positive determinant gives a lower bound on the square root.
The derivative of its product with h has a polynomial numerator. -/
namespace T22.Weak.Model
open T22.Strong.Model Real Moment.Theta
noncomputable section

def calibrated (x y z : ℝ) := √(D x y z) * series h x y z - 1

theorem axe (x : ℝ) : ax (weak x) = 2000000*x := by unfold ax weak; ring
theorem aye (x : ℝ) : ay (rim x) = 2000000*x := by unfold ay rim; ring

private theorem d_ineq {a : ℕ} {U V e : ℝ} {x y z : ℝ} {t : Tensor}
    (ha : a = 140022 ∨ a = 280000)
    (hd : rs (a:ℝ) (2000000*x) (2000000*y) (2000000*z) U V = e)
    (hb : |e| ≤ t.cost) (hc : 125000000*cost t ≤ 2^56*a*2000000^2) :
    |D x y z * (2000000/a * V / 2^56) + (y*z-x)*(U / 2^56)| ≤ 1/125000000 := by
  rw [cost_eq] at hc
  have hn := Nat.cast_le (α := ℝ) |>.mpr hc
  unfold rs ds at hd
  unfold D
  rcases ha with rfl|rfl <;> push_cast at hd hn ⊢
  all_goals exact abs_le.mpr ⟨by linarith only [hd,hn,(abs_le.mp hb).1],
      by linarith only [hd,hn,(abs_le.mp hb).2]⟩

theorem calibrate {x y z u v : ℝ} {f : ℝ → ℝ}
    (hp : 0 < D x y z) (hroot : 0.2 ≤ √(D x y z)) (h0 : f x = u)
    (hd : HasDerivAt f v x)
    (hb : |D x y z * v + (y*z-x)*u| ≤ 1/125000000) :
    control (fun t => √(D t y z) * f t - 1) x (1/25000000) :=
  have hr := Real.sqrt_pos.mpr hp
  let r := √(D x y z)
  have hder := (((dx_D x y z).sqrt hp.ne').mul hd).sub_const 1
  have e : (2*(y*z-x)/(2*r)*f x + r*v)*r = D x y z*v + (y*z-x)*u :=
    calc
      _ = 2*(y*z-x)/(2*r)*r*u + r^2*v := by rw [h0]; ring
      _ = _ := by
        rw [show r^2 = D x y z from Real.sq_sqrt hp.le]
        have eq : 2*(y*z-x)/(2*r)*r = y*z-x := by
          have hn : r ≠ 0 := hr.ne'
          field_simp
        rw [eq,add_comm]
  have hl : 1/125000000 ≤ (1/25000000:ℝ)*r := by
    unfold r
    linarith only [hroot]
  ⟨_,hder,(mul_le_mul_iff_left₀ hr).mp (by rw [show ∀ t, |t| * r = |t*r| from fun t => by rw [abs_mul,abs_of_pos (show 0 < r from hr)],e]; exact hb.trans hl)⟩

variable {x y z : ℝ}

theorem calibrated_x (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun a => calibrated a y z) x (1/25000000) := by
  have hd := r0_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at hd
  exact calibrate (f := fun a => series h a y z) (D_pos hx hy hz) (root_bound hx hy hz) rfl
    (dx h x y z) (d_ineq (t:=r0) (a:=140022) (Or.inl rfl) hd (upper r0 x y z hx hy hz) r0_size)

theorem calibrated_y (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun a => calibrated x a z) y (1/25000000) := by
  have hd := r1_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at hd
  have hp : 0 < D y x z := by rw [D_swap]; exact D_pos hx hy hz
  have hr : 0.2 ≤ √(D y x z) := by rw [D_swap]; exact root_bound hx hy hz
  have hc := calibrate (f := fun a => series h x a z) hp hr rfl (dy h x y z)
    (d_ineq (t:=r1) (a:=280000) (Or.inr rfl) hd (upper r1 x y z hx hy hz) r1_size)
  have ee : (fun a => calibrated x a z) = (fun a => √(D a x z) * series h x a z - 1) :=
    funext fun a => by rw [calibrated,D_swap]
  exact ee.symm ▸ hc

theorem calibrated_z (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun a => calibrated x y a) z (1/25000000) := by
  have hd := r2_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at hd
  have hp : 0 < D z y x := by rw [D_rev]; exact D_pos hx hy hz
  have hr : 0.2 ≤ √(D z y x) := by rw [D_rev]; exact root_bound hx hy hz
  have hc := calibrate (f := fun a => series h x y a) hp hr rfl (dz h x y z)
    (d_ineq (t:=r2) (a:=280000) (Or.inr rfl) hd (upper r2 x y z hx hy hz) r2_size)
  have ee : (fun a => calibrated x y a) = (fun a => √(D a y x) * series h x y a - 1) :=
    funext fun a => by rw [calibrated,D_rev]
  exact ee.symm ▸ hc

theorem h_error (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    |series h x y z - (√(D x y z))⁻¹| ≤ 1/12500000 :=
  have hb : |calibrated x y z| ≤ 1/1000000000 + 0.350011 * (1/25000000) :=
    box (f := calibrated) hx hy hz (by norm_num) h_center
      (fun _ ht => calibrated_x ht hy hz) (fun _ ht => calibrated_y mid₁ ht hz)
      (fun _ ht => calibrated_z mid₁ mid₂ ht)
  have hr := Real.sqrt_pos.mpr (D_pos hx hy hz)
  have he : √(D x y z) * (series h x y z - (√(D x y z))⁻¹) = calibrated x y z := by
    rw [mul_sub,mul_inv_cancel₀ hr.ne',calibrated]
  (mul_le_mul_iff_right₀ hr).mp (by
    rw [show ∀ t, √(D x y z) * |t| = |√(D x y z)*t| from fun t => by rw [abs_mul, abs_of_pos hr],he]
    linarith only [hb,root_bound hx hy hz])

end
end T22.Weak.Model
