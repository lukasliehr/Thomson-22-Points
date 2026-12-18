import T22.ChartFitBridge

/-! The same six reference functions cover the two face domains.
The vertex opposite the first side is treated first. -/
noncomputable section
namespace T22.Price.Chart.Fit.Lift

theorem standard (x : ℝ) : Height.unit false false x = Strong.Model.unit x := by
  norm_num [Height.unit,lo,hi,width,Strong.Model.unit]
  ring
theorem weak (x : ℝ) : Height.unit true false x = Moment.Theta.weak x := by
  norm_num [Height.unit,lo,hi,width,Moment.Theta.weak]
  ring
theorem rim (x : ℝ) : Height.unit false true x = Moment.Theta.rim x := by
  norm_num [Height.unit,lo,hi,width,Moment.Theta.rim]
  ring

theorem base_main {x y z : ℝ} (hx : x ∈ box false false) (hy : y ∈ box false false)
    (hz : z ∈ box false false) :
    |Strong.angle x y z - mainAngle.model (Height.unit false false x)
      (Height.unit false false y) (Height.unit false false z)| ≤ 2/1000000 := by
  rw [standard,standard,standard]
  exact Strong.Model.accurate _ hx _ hy _ hz

theorem nearA00 : Near false 0 mainAngle 0 1 2 (2/1000000) :=
  fun _ _ _ hx hy hz => base_main hx hy hz
theorem nearA01 : Near false 1 mainAngle 1 2 0 (2/1000000) :=
  fun _ _ _ hx hy hz => base_main hy hz hx
theorem nearA02 : Near false 2 mainAngle 2 0 1 (2/1000000) :=
  fun _ _ _ hx hy hz => base_main hz hx hy

theorem nearA10 : Near true 0 (inserted false) 0 1 2 (1/4000000) := by
  intro x y z hx hy hz
  change |Strong.angle x y z - (inserted false).model (Height.unit true false x)
    (Height.unit false true y) (Height.unit false true z)| ≤ _
  rw [weak,rim,rim]
  exact Weak.Model.accurate false x y z hx hy hz

theorem nearA21 : Near true 1 (inserted true) 0 1 2 (1/4000000) := by
  intro x y z hx hy hz
  change |Strong.angle y z x - (inserted true).model (Height.unit true false x)
    (Height.unit false true y) (Height.unit false true z)| ≤ _
  have e : Strong.angle y z x = Strong.angle y x z := by
    rw [Strong.angle,Strong.angle,mul_comm z x,mul_comm (Real.sqrt (1-z^2))]
  rw [e,weak,rim,rim]
  exact Weak.Model.accurate true x y z hx hy hz

theorem nearA22 : Near true 2 (inserted true) 0 2 1 (1/4000000) := by
  intro x y z hx hy hz
  change |Strong.angle z x y - (inserted true).model (Height.unit true false x)
    (Height.unit false true z) (Height.unit false true y)| ≤ _
  rw [weak,rim,rim]
  exact Weak.Model.accurate true x z y hx hz hy

theorem nearH00 (h : Height.Accurate) : Near false 5 (up 0) 0 1 2 (5/10^6) :=
  fun _ _ _ hx hy hz => h false hx hy hz 0
theorem nearH01 (h : Height.Accurate) : Near false 8 (up 0) 1 2 0 (5/10^6) :=
  fun _ _ _ hx hy hz => h false hx hy hz 1
theorem nearH02 (h : Height.Accurate) : Near false 11 (up 0) 2 0 1 (5/10^6) :=
  fun _ _ _ hx hy hz => h false hx hy hz 2
theorem nearH10 (h : Height.Accurate) : Near true 5 (up 1) 0 1 2 (5/10^6) :=
  fun _ _ _ hx hy hz => h true hx hy hz 0
theorem nearH21 (h : Height.Accurate) : Near true 8 (up 2) 0 1 2 (5/10^6) :=
  fun _ _ _ hx hy hz => h true hx hy hz 1
theorem nearH22 (h : Height.Accurate) : Near true 11 (up 2) 0 2 1 (5/10^6) :=
  fun _ _ _ hx hy hz => h true hx hy hz 2

end T22.Price.Chart.Fit.Lift
