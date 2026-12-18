import T22.PriceChartStatus
import T22.PriceFrame

/-! Faces in the insertion comparison. Coordinates follow the cyclic
order of the opposite sides. Both charts use degree five in each axis. -/
noncomputable section
namespace T22.Price.Chart.Fit
open Finset

def count (weak rim : Bool) : ℕ :=
  if weak then 6 else if rim then 12 else 8

def lo (weak rim : Bool) : ℝ :=
  if weak then 0.334978 else if rim then 0.515 else 0.475

def hi (weak : Bool) : ℝ := if weak then 0.475 else 0.795
def width (weak rim : Bool) := hi weak - lo weak rim

def coord (weak rim : Bool) (i : ℕ) (u : ℝ) :=
  lo weak rim + width weak rim * (i+u) / count weak rim

def value (x y z : ℝ) : Fin 12 → ℝ :=
  ![Strong.angle x y z,Strong.angle y z x,Strong.angle z x y,
    (shape x z y 1) 0, (shape x z y 1) 1, (shape x z y 1) 2,
    (shape y x z 1) 0, (shape y x z 1) 1, (shape y x z 1) 2,
    (shape z y x 1) 0, (shape z y x 1) 1, (shape z y x 1) 2]

def basis (u : ℝ) (a : Fin 6) : ℝ :=
  (Nat.choose 5 a.val : ℝ) * u ^ a.val * (1-u)^(5-a.val)

def eval₁ (u : ℝ) (g : Fin 6 → ℝ) : ℝ := ∑ a, basis u a * g a
def eval (u v t : ℝ) (g : Fin 6 → Fin 6 → Fin 6 → ℝ) :=
  eval₁ u fun a => eval₁ v fun b => eval₁ t fun c => g a b c

theorem sum_one (u : ℝ) : ∑ a, basis u a = 1 := by
  norm_num [basis, Fin.sum_univ_succ, Nat.choose]
  ring

theorem basis_nn {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (a : Fin 6) :
    0 ≤ basis u a :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))
    (pow_nonneg (sub_nonneg.mpr hu.2) _)

theorem coord_box {w r : Bool} {i : ℕ} {u : ℝ} (h : i < count w r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    coord w r i u ∈ box w r := by
  have h' : (i:ℝ)+1 ≤ (count w r:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have h0 : 0 ≤ (i:ℝ) := Nat.cast_nonneg i
  cases w <;> cases r <;> norm_num [coord,lo,hi,width,count,box] at h' ⊢ <;>
    constructor <;> linarith only [h',h0,hu.1,hu.2]

theorem cover (w r : Bool) {x : ℝ} (hx : x ∈ box w r) :
    ∃ i < count w r, ∃ u ∈ Set.Icc (0:ℝ) 1, x = coord w r i u := by
  have hn : 0 < (count w r:ℝ) := by cases w <;> cases r <;> norm_num [count]
  have hw : 0 < width w r := by cases w <;> cases r <;> norm_num [width,hi,lo]
  have hx' : lo w r ≤ x ∧ x ≤ hi w := by cases w <;> cases r <;> exact hx
  let v := (x-lo w r)/width w r*count w r
  have hv : 0 ≤ v := mul_nonneg (div_nonneg (sub_nonneg.mpr hx'.1) hw.le) hn.le
  have hl : v ≤ count w r :=
    mul_le_of_le_one_left hn.le ((div_le_one hw).mpr (sub_le_sub hx'.2 le_rfl))
  have cut : ∃ i < count w r, (i:ℝ) ≤ v ∧ v ≤ i+1 := by
    rcases lt_or_eq_of_le hl with h|h
    · exact ⟨⌊v⌋₊,Nat.floor_lt hv |>.mpr h,Nat.floor_le hv,(Nat.lt_floor_add_one v).le⟩
    · have h1 : 1 ≤ count w r := by cases w <;> cases r <;> decide
      exact ⟨count w r-1,by omega,by rw [Nat.cast_sub h1,Nat.cast_one,h]; linarith,
        by rw [Nat.cast_sub h1,Nat.cast_one,h]; linarith⟩
  obtain ⟨i,hi,ha,hb⟩ := cut
  refine ⟨i,hi,v-i,⟨sub_nonneg.mpr ha,by linarith only [hb]⟩,?_⟩
  rw [coord,add_sub_cancel]
  unfold v
  field_simp
  ring

end T22.Price.Chart.Fit
