import T22.ChartHeightReal

/-! Heights above each side of a face, on the same two chart boxes
used by the price comparison. All six chart occurrences use only
three certified approximants. -/
noncomputable section
namespace T22.Price.Chart.Fit.Height
open Real

theorem unit_bound (w r : Bool) {x : ℝ} (h : x ∈ box w r) : |unit w r x| ≤ 1 :=
  have e : lo w r ≤ x ∧ x ≤ hi w := by cases w <;> cases r <;> exact h
  by cases w <;> cases r <;> norm_num [lo,hi,width,unit] at e ⊢ <;>
       rw [abs_le] <;> constructor <;> linarith only [e.1,e.2]

theorem actual (x y z : ℝ) : (shape x y z 1) 2 = √(delta x y z) / √(1-x^2) :=
  by simp only [shape,point,scale,one_mul]; rfl

theorem flip_delta (x y z : ℝ) : delta x y z = delta x z y := by unfold delta; ring
theorem swap_delta (x y z : ℝ) : delta x y z = delta y x z := by unfold delta; ring

theorem contact {x y z : ℝ} (hx : x ∈ box false false)
    (hy : y ∈ box false false) (hz : z ∈ box false false) :
    |(shape x z y 1) 2 - poly 0 (unit false false x) (unit false false y) (unit false false z)| ≤
      5/10^6 :=
  have e (t : ℝ) : physX 0 (unit false false t) = t :=
    by norm_num [physX,ax,unit,lo,hi,width]; ring
  have f (t : ℝ) : physY 0 (unit false false t) = t :=
    by norm_num [physY,byz,unit,lo,hi,width]; ring
  have a : base 0 (unit false false x) (unit false false y) = x := e _
  by simpa only [actual,e,f,a,flip_delta x z y] using
       real_error 0 (unit_bound _ _ hx) (unit_bound _ _ hy) (unit_bound _ _ hz)

theorem inserted {x y z : ℝ} (hx : x ∈ box true false)
    (hy : y ∈ box false true) (hz : z ∈ box false true) :
    |(shape x z y 1) 2 - poly 1 (unit true false x) (unit false true y) (unit false true z)| ≤
      5/10^6 :=
  have e (t : ℝ) : physX 1 (unit true false t) = t :=
    by norm_num [physX,ax,unit,lo,hi,width]; ring
  have f (t : ℝ) : physY 1 (unit false true t) = t :=
    by norm_num [physY,byz,unit,lo,hi,width]; ring
  have a : base 1 (unit true false x) (unit false true y) = x := e _
  by simpa only [actual,e,f,a,flip_delta x z y] using
       real_error 1 (unit_bound _ _ hx) (unit_bound _ _ hy) (unit_bound _ _ hz)

theorem at_rim {x y z : ℝ} (hx : x ∈ box true false)
    (hy : y ∈ box false true) (hz : z ∈ box false true) :
    |(shape y x z 1) 2 - poly 2 (unit true false x) (unit false true y) (unit false true z)| ≤
      5/10^6 :=
  have e (t : ℝ) : physX 2 (unit true false t) = t :=
    by norm_num [physX,ax,unit,lo,hi,width,show (2 : Fin 3) ≠ 0 by decide]; ring
  have f (t : ℝ) : physY 2 (unit false true t) = t :=
    by norm_num [physY,byz,unit,lo,hi,width,show (2 : Fin 3) ≠ 0 by decide]; ring
  have a : base 2 (unit true false x) (unit false true y) = y := f _
  by simpa only [actual,e,f,a,swap_delta y x z] using
       real_error 2 (unit_bound _ _ hx) (unit_bound _ _ hy) (unit_bound _ _ hz)

theorem accurate (w : Bool) {x y z : ℝ} (hx : x ∈ box w false) (hy : y ∈ box false w)
    (hz : z ∈ box false w) (a : Fin 3) :
    |value x y z (col a) - approximation w x y z a| ≤ 5/10^6 := by
  cases w <;> fin_cases a
  · exact contact hx hy hz
  · exact contact hy hz hx
  · exact contact hz hx hy
  · exact inserted hx hy hz
  · exact at_rim hx hy hz
  · have e : (shape z y x 1) 2 = (shape z x y 1) 2 :=
      by rw [actual,actual,flip_delta z y x]
    change |(shape z y x 1) 2 - poly 2 (unit true false x) (unit false true z) (unit false true y)| ≤ 5/10^6
    rw [e]
    exact at_rim hx hz hy

end T22.Price.Chart.Fit.Height
