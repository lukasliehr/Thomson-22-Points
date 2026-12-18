import T22.LocalWeakLaws
import T22.LocalWeakErrors

/-! Both signed scalar fits on the weak face. The enlarged series are
used only for their differential error, then compared coefficientwise
with the smaller degree-sixteen tables. -/
namespace T22.Weak.Model
open T22.Strong.Model Moment.Theta Real
noncomputable section

variable {x y z : ℝ}

def err (p : Bool) (x y z : ℝ) :=
  series (if p then f else g) x y z - (if p then Strong.angle y x z else Strong.angle x y z)

theorem axis_gx (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun u => err false u y z) x (1/2500000) := by
  have eq := e0_point (weak x) (rim y) (rim z)
  have hd := angle_x (wi hx) (wj hy) (wj hz) (D_pos hx hy hz)
  exact ⟨_, (dx g x y z).sub hd,
    err_first (t:=e0) (a:=140022) (Or.inl rfl) eq
      (upper e0 x y z hx hy hz) e0_size (h_error hx hy hz)⟩

theorem axis_gy (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun u => err false x u z) y (1/2500000) := by
  have eq := e1_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at eq
  have hd := angle_y (wi hx) (wj hy) (wj hz) (D_pos hx hy hz)
  exact ⟨_, (dy g x y z).sub hd,
    err_incident (t:=e1) (a:=280000) (Or.inr rfl) (wi hx) (wj hy) (wj hz) eq
      (upper e1 x y z hx hy hz) e1_size (h_error hx hy hz)⟩

theorem axis_gz (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun u => err false x y u) z (1/2500000) := by
  have eq := e2_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at eq
  have hd := angle_z (wi hx) (wj hy) (wj hz) (D_pos hx hy hz)
  exact ⟨_, (dz g x y z).sub hd,
    err_incident (t:=e2) (a:=280000) (Or.inr rfl) (wi hx) (wj hz) (wj hy) eq
      (upper e2 x y z hx hy hz) e2_size (h_error hx hy hz)⟩

theorem axis_fx (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun u => err true u y z) x (1/2500000) := by
  have eq := b0_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at eq
  have hD : 0 < D y x z := by rw [D_swap]; exact D_pos hx hy hz
  have hd := angle_y (wj hy) (wi hx) (wj hz) hD
  rw [D_swap y x z] at hd
  exact ⟨_, (dx f x y z).sub hd,
    err_incident (t:=b0) (a:=140022) (Or.inl rfl) (wj hy) (wi hx) (wj hz) eq
      (upper b0 x y z hx hy hz) b0_size (h_error hx hy hz)⟩

theorem axis_fy (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun u => err true x u z) y (1/2500000) := by
  have eq := b1_point (weak x) (rim y) (rim z)
  have hD : 0 < D y x z := by rw [D_swap]; exact D_pos hx hy hz
  have hd := angle_x (wj hy) (wi hx) (wj hz) hD
  rw [D_swap y x z] at hd
  exact ⟨_, (dy f x y z).sub hd,
    err_first (t:=b1) (a:=280000) (Or.inr rfl) eq
      (upper b1 x y z hx hy hz) b1_size (h_error hx hy hz)⟩

theorem axis_fz (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    control (fun u => err true x y u) z (1/2500000) := by
  have eq := b2_point (weak x) (rim y) (rim z)
  rw [axe,aye,aye] at eq
  have hD : 0 < D y x z := by rw [D_swap]; exact D_pos hx hy hz
  have hd := angle_z (wj hy) (wi hx) (wj hz) hD
  rw [D_swap y x z] at hd
  exact ⟨_, (dz f x y z).sub hd,
    err_incident (t:=b2) (a:=280000) (Or.inr rfl) (wj hy) (wj hz) (wi hx) eq
      (upper b2 x y z hx hy hz) b2_size (h_error hx hy hz)⟩

theorem deviation (p : Bool) (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    |err p x y z| ≤ 1/100000000 + 0.350011 * (1/2500000) :=
  match p with
  | false =>
    box (f := err false) hx hy hz (by norm_num) g_center
      (fun _ ha => axis_gx ha hy hz) (fun _ ha => axis_gy mid₁ ha hz)
      (fun _ ha => axis_gz mid₁ mid₂ ha)
  | true =>
    box (f := err true) hx hy hz (by norm_num) f_center
      (fun _ ha => axis_fx ha hy hz) (fun _ ha => axis_fy mid₁ ha hz)
      (fun _ ha => axis_fz mid₁ mid₂ ha)

private theorem nearby {a b e : ℝ} {t : Tensor}
    (he : a - 16*b = e) (hb : |e| ≤ t.cost) (hc : 12500000*cost t ≤ 2^56) :
    |a / 2^56 - b / 2^52| ≤ 1/12500000 := by
  rw [cost_eq] at hc
  have hn := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hn
  exact abs_le.mpr ⟨by linarith only [he,hn,(abs_le.mp hb).1],
    by linarith only [he,hn,(abs_le.mp hb).2]⟩

theorem approximation (p : Bool) (hx : x ∈ I) (hy : y ∈ J) (hz : z ∈ J) :
    |series (if p then f else g) x y z - fit p x y z| ≤ 1/12500000 :=
  match p with
  | false =>
    nearby (t:=change0) (change0_point (weak x) (rim y) (rim z))
      (upper change0 x y z hx hy hz) change0_size
  | true =>
    nearby (t:=change1) (change1_point (weak x) (rim y) (rim z))
      (upper change1 x y z hx hy hz) change1_size

theorem accurate (p : Bool) : Accurate p := by
  intro x y z hx hy hz
  have hb := deviation p hx hy hz
  have ha := approximation p hx hy hz
  unfold err at hb
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hb).2,(abs_le.mp ha).1],
    by linarith only [(abs_le.mp hb).1,(abs_le.mp ha).2]⟩

end
end T22.Weak.Model
