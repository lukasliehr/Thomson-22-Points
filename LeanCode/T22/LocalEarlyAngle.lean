import T22.LocalAngleAccurate
import T22.LocalWeakAccurate
import T22.PriceTrig

/-! Exact coefficient tensors for the sum of all three angles and
for the turn opposite a designated inserted edge. The unscaled
coefficients are integers at denominator 2^52. -/
noncomputable section
namespace T22.EarlyAngle
open CAP.Wsos Finset
abbrev Coeff := ℕ → ℕ → ℕ → ℤ

def total (x y z : ℝ) :=
  Strong.angle x y z + Strong.angle y x z + Strong.angle z x y

def eval (n : ℕ) (c : Coeff) (x y z : ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
    (c i j k:ℝ)*tV x i*tV y j*tV z k

def strong : Coeff := fun i j k =>
  Strong.Model.num i j k + Strong.Model.num j k i + Strong.Model.num k i j
def weak : Coeff := fun i j k =>
  Weak.Model.num false i j k + Weak.Model.num true i j k + Weak.Model.num true i k j
def turn : Coeff := fun i j k =>
  Weak.Model.num true i k j + Weak.Model.num true i j k - Weak.Model.num false i j k

def ordinary (x y z : ℝ) :=
  eval 11 strong (Strong.Model.unit x) (Strong.Model.unit y) (Strong.Model.unit z) / 2^52
def inserted (x y z : ℝ) :=
  eval 17 weak (Moment.Theta.weak x) (Moment.Theta.rim y) (Moment.Theta.rim z) / 2^52
def rotation (x y z : ℝ) :=
  eval 17 turn (Moment.Theta.weak x) (Moment.Theta.rim y) (Moment.Theta.rim z) / 2^52

theorem rotate (n : ℕ) (c : Coeff) (x y z : ℝ) :
    eval n (fun i j k => c j k i) x y z = eval n c y z x := by
  unfold eval
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rotate' (n : ℕ) (c : Coeff) (x y z : ℝ) :
    eval n (fun i j k => c k i j) x y z = eval n c z x y :=
  (rotate n (fun i j k => c j k i) x y z).trans (rotate n c y z x)

theorem swap (n : ℕ) (c : Coeff) (x y z : ℝ) :
    eval n (fun i j k => c i k j) x y z = eval n c x z y := by
  unfold eval
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem plus (n : ℕ) (c d : Coeff) (x y z : ℝ) :
    eval n (fun i j k => c i j k + d i j k) x y z = eval n c x y z + eval n d x y z :=
  by simp only [eval,Int.cast_add,add_mul,sum_add_distrib]

theorem minus (n : ℕ) (c d : Coeff) (x y z : ℝ) :
    eval n (fun i j k => c i j k - d i j k) x y z = eval n c x y z - eval n d x y z :=
  by simp only [eval,Int.cast_sub,sub_mul,sum_sub_distrib]

theorem ordinary_eq (x y z : ℝ) :
    ordinary x y z = Strong.Model.fit x y z + Strong.Model.fit y z x + Strong.Model.fit z x y := by
  unfold ordinary strong
  rw [plus 11 _ (fun i j k => Strong.Model.num k i j),
    plus 11 Strong.Model.num (fun i j k => Strong.Model.num j k i),
    rotate 11 Strong.Model.num,rotate' 11 Strong.Model.num,add_div,add_div]
  rfl

theorem inserted_eq (x y z : ℝ) :
    inserted x y z = Weak.Model.fit false x y z + Weak.Model.fit true x y z +
      Weak.Model.fit true x z y := by
  unfold inserted weak
  rw [plus 17 _ (fun i j k => Weak.Model.num true i k j),
    plus 17 (Weak.Model.num false) (Weak.Model.num true),swap 17 (Weak.Model.num true),add_div,add_div]
  rfl

theorem rotation_eq (x y z : ℝ) :
    rotation x y z = Weak.Model.fit true x z y + Weak.Model.fit true x y z -
      Weak.Model.fit false x y z := by
  unfold rotation turn
  rw [minus 17 _ (Weak.Model.num false),
    plus 17 (fun i j k => Weak.Model.num true i k j) (Weak.Model.num true),swap 17 (Weak.Model.num true),sub_div,add_div]
  rfl

variable {x y z : ℝ}

theorem ordinary_err (hx : x ∈ Set.Icc (0.475:ℝ) 0.795)
    (hy : y ∈ Set.Icc (0.475:ℝ) 0.795) (hz : z ∈ Set.Icc (0.475:ℝ) 0.795) :
    |total x y z - ordinary x y z| ≤ 6/10^6 := by
  have h₁ := abs_le.mp (Strong.Model.accurate x hx y hy z hz)
  have h₂ := abs_le.mp (Strong.Model.accurate y hy z hz x hx)
  have h₃ := abs_le.mp (Strong.Model.accurate z hz x hx y hy)
  have h : Strong.angle y x z = Strong.angle y z x := by simp only [Strong.angle,mul_comm]
  rw [ordinary_eq,total,h]
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1],by linarith only [h₁.2,h₂.2,h₃.2]⟩

theorem inserted_err (hx : x ∈ Set.Icc (0.334978:ℝ) 0.475)
    (hy : y ∈ Set.Icc (0.515:ℝ) 0.795) (hz : z ∈ Set.Icc (0.515:ℝ) 0.795) :
    |total x y z - inserted x y z| ≤ 3/4000000 := by
  have h₁ := abs_le.mp (Weak.Model.accurate false x y z hx hy hz)
  have h₂ := abs_le.mp (Weak.Model.accurate true x y z hx hy hz)
  have h₃ := abs_le.mp (Weak.Model.accurate true x z y hx hz hy)
  simp only [if_true,Bool.false_eq_true,if_false] at h₁ h₂ h₃
  rw [inserted_eq,total]
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1,h₃.1],by linarith only [h₁.2,h₂.2,h₃.2]⟩

theorem rotation_err (hx : x ∈ Set.Icc (0.334978:ℝ) 0.475)
    (hy : y ∈ Set.Icc (0.515:ℝ) 0.795) (hz : z ∈ Set.Icc (0.515:ℝ) 0.795) :
    |Price.Chart.turn x y z - rotation x y z| ≤ 3/4000000 := by
  have h₁ := abs_le.mp (Weak.Model.accurate false x y z hx hy hz)
  have h₂ := abs_le.mp (Weak.Model.accurate true x y z hx hy hz)
  have h₃ := abs_le.mp (Weak.Model.accurate true x z y hx hz hy)
  simp only [if_true,Bool.false_eq_true,if_false] at h₁ h₂ h₃
  rw [rotation_eq,Price.Chart.turn]
  exact abs_le.mpr ⟨by linarith only [h₁.2,h₂.1,h₃.1],by linarith only [h₁.1,h₂.2,h₃.2]⟩

end T22.EarlyAngle
