import T22.ChartSideTensor

/-! The sum and difference coordinates of all three edge frames on
every piece are certified by one scalar bound and one packed test. -/
noncomputable section
namespace T22.Price.Chart.Fit
namespace Side

theorem times_bound {d : Bool} {x y z v f : ℝ}
    (hy : y ∈ Set.Icc (0:ℝ) 0.795) (hz : z ∈ Set.Icc (0:ℝ) 0.795)
    (hf : |(2:ℝ)^26 / roots d x - f| ≤ 280)
    (hv : |v - f*combine d z y| ≤ 5) :
    |(2:ℝ)^26 * (combine d z y / roots d x) - v| ≤ 810 := by
  have hq : |combine d z y| ≤ 2 := by
    cases d <;> simp only [combine,Bool.false_eq_true,if_false,if_true] <;>
      exact abs_le.mpr ⟨by linarith only [hy.1,hy.2,hz.1,hz.2],
        by linarith only [hy.1,hy.2,hz.1,hz.2]⟩
  have hh : |((2:ℝ)^26 / roots d x - f)*combine d z y| ≤ 280*2 :=
    (abs_mul _ _).trans_le (mul_le_mul hf hq (abs_nonneg _) (by norm_num))
  have e : (2:ℝ)^26 * (combine d z y / roots d x) =
      ((2:ℝ)^26 / roots d x - f)*combine d z y + f*combine d z y := by ring
  rw [e]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,(abs_le.mp hv).2],
    by linarith only [(abs_le.mp hh).2,(abs_le.mp hv).1]⟩

variable {w : Bool} {i j k : ℕ} {u v t : ℝ}

theorem axis0 (hi : i < count w false) (hj : j < count false w) (hk : k < count false w)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (d : Bool) :
    |(2:ℝ)^26 * (combine d (coord false w k t) (coord false w j v) /
      roots d (coord w false i u)) - raw w i j k u v t (if d then 4 else 3)| ≤ 810 := by
  have hc := close (w:=w) (i:=i) (j:=j) (k:=k) (r:=if d then 4 else 3)
    (p:=⟨(coeff w false i d),plain,(line false w k)⟩)
    (q:=⟨(coeff w false i d),(line false w j),plain⟩)
    (d:=d) hu hv ht
    (by intro a b c; simpa only [Plane.value,plain,mul_one,one_mul,mul_comm] using
        small hi hk d a c)
    (by intro a b c; simpa only [Plane.value,plain,mul_one,one_mul,mul_comm] using
        small hi hj d a b)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (trial_ok hi hj hk d)).1).1
  refine times_bound (box_unit hj hv) (box_unit hk ht) (error d hi hu) ?_
  simp only [unit,linear] at hc
  convert hc using 3
  cases d <;> norm_num [combine,M] <;> ring

theorem axis1 (hi : i < count w false) (hj : j < count false w) (hk : k < count false w)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (d : Bool) :
    |(2:ℝ)^26 * (combine d (coord w false i u) (coord false w k t) /
      roots d (coord false w j v)) - raw w i j k u v t (if d then 7 else 6)| ≤ 810 := by
  have hc := close (w:=w) (i:=i) (j:=j) (k:=k) (r:=if d then 7 else 6)
    (p:=⟨(line w false i),(coeff false w j d),plain⟩)
    (q:=⟨plain,(coeff false w j d),(line false w k)⟩)
    (d:=d) hu hv ht
    (by intro a b c; simpa only [Plane.value,plain,mul_one,one_mul,mul_comm] using
        small hj hi d b a)
    (by intro a b c; simpa only [Plane.value,plain,mul_one,one_mul,mul_comm] using
        small hj hk d b c)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (trial_ok hi hj hk d)).1).2
  refine times_bound (box_unit hk ht) (box_unit hi hu) (error d hj hv) ?_
  simp only [unit,linear] at hc
  convert hc using 3
  cases d <;> norm_num [combine,M] <;> ring

theorem axis2 (hi : i < count w false) (hj : j < count false w) (hk : k < count false w)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (d : Bool) :
    |(2:ℝ)^26 * (combine d (coord false w j v) (coord w false i u) /
      roots d (coord false w k t)) - raw w i j k u v t (if d then 10 else 9)| ≤ 810 := by
  have hc := close (w:=w) (i:=i) (j:=j) (k:=k) (r:=if d then 10 else 9)
    (p:=⟨plain,(line false w j),(coeff false w k d)⟩)
    (q:=⟨(line w false i),plain,(coeff false w k d)⟩)
    (d:=d) hu hv ht
    (by intro a b c; simpa only [Plane.value,plain,mul_one,one_mul,mul_comm] using
        small hk hj d c b)
    (by intro a b c; simpa only [Plane.value,plain,mul_one,one_mul,mul_comm] using
        small hk hi d c a)
    (Bool.and_eq_true_iff.mp (trial_ok hi hj hk d)).2
  refine times_bound (box_unit hi hu) (box_unit hj hv) (error d hk ht) ?_
  simp only [unit,linear] at hc
  convert hc using 3
  cases d <;> norm_num [combine,M] <;> ring

end Side

theorem side_accurate (w : Bool) (i j k : ℕ) (hi : i < count w false)
    (hj : j < count false w) (hk : k < count false w) (u v t : ℝ)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (r : Fin 12) (hr : 3 ≤ r.val ∧ r.val % 3 ≠ 2) :
    |2^26 * value (coord w false i u) (coord false w j v) (coord false w k t) r -
       eval u v t (fun a b c => (tensor w i j k a b c r : ℝ))| ≤ 810 := by
  have h : r = 3 ∨ r = 4 ∨ r = 6 ∨ r = 7 ∨ r = 9 ∨ r = 10 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Side.axis0 hi hj hk hu hv ht false
  · exact Side.axis0 hi hj hk hu hv ht true
  · exact Side.axis1 hi hj hk hu hv ht false
  · exact Side.axis1 hi hj hk hu hv ht true
  · exact Side.axis2 hi hj hk hu hv ht false
  · exact Side.axis2 hi hj hk hu hv ht true

end T22.Price.Chart.Fit
#print axioms T22.Price.Chart.Fit.side_accurate
