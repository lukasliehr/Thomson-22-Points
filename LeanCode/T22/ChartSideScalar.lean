import T22.ChartSideBern

/-! A norm estimate on the univariate reciprocal square root uses
only the two integer Bernstein inequalities on its interval. -/
noncomputable section
namespace T22.Price.Chart.Fit.Side
open Real Finset

def den (d : Bool) (x : ℝ) := if d then 2-2*x else 2+2*x
def roots (d : Bool) (x : ℝ) := Real.sqrt (den d x)

theorem line_eq (w r : Bool) (i : ℕ) (a : Fin 6) :
    (line w r i a:ℝ) = M * coord w r i ((a.val:ℝ)/5) := by
  cases w <;> cases r <;>
    norm_num [line,Nat.add_eq,Nat.mul_eq,start,step,M,coord,width,hi,lo,count] <;> ring

theorem valid {w r : Bool} {i : ℕ} (hi : i < count w r) (d : Bool) :
    scalar (line w r i) (coeff w r i d) d := by
  cases w <;> cases r
  · exact scalar₀ ⟨i,hi⟩ d
  · exact scalar₂ ⟨i,hi⟩ d
  · exact scalar₁ ⟨i,hi⟩ d
  · exact scalar₁ ⟨i,hi⟩ d

variable {w r : Bool} {i : ℕ} {u : ℝ}
theorem box_unit (hi : i < count w r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    coord w r i u ∈ Set.Icc (0:ℝ) 0.795 :=
  have h := coord_box hi hu
  by cases w <;> cases r <;> norm_num [box] at h <;>
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

theorem den_pos (d : Bool) (hi : i < count w r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    0 < den d (coord w r i u) := by
  have e := box_unit hi hu
  cases d <;> simp only [den,Bool.false_eq_true,if_false,if_true] <;> linarith only [e.1,e.2]

theorem blend (d : Bool) (hi : i < count w r) (u : ℝ) :
    (1-u)*(factor (line w r i) d 0:ℝ) + u*(factor (line w r i) d 1:ℝ) =
      M * den d (coord w r i u) := by
  have hd := (valid hi d).1
  have hh (a : Fin 6) : 2 * line w r i a ≤ 2 * M := Nat.mul_le_mul_left _ (hd a)
  have h₁ : factor (line w r i) d 0 =
      (if d then 2*M-2*line w r i 0 else 2*M+2*line w r i 0) := rfl
  have h₂ : factor (line w r i) d 1 =
      (if d then 2*M-2*line w r i 5 else 2*M+2*line w r i 5) := rfl
  rw [h₁,h₂]
  cases d <;> simp only [den,Bool.false_eq_true,if_false,if_true,Nat.cast_add,
    Nat.cast_sub (hh _),Nat.cast_mul,Nat.cast_ofNat,line_eq,coord,Fin.val_zero,
    show (5:Fin 6).val = 5 from rfl,Nat.cast_zero] <;> ring

theorem error (d : Bool) (hi : i < count w r) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    |(2:ℝ)^26 / roots d (coord w r i u) - bern u (coeff w r i d)| ≤ 280 := by
  let f := coeff w r i d
  let x := coord w r i u
  have ht := bounds (valid hi d) hu
  dsimp only at ht
  rw [blend d hi u] at ht
  have hd := den_pos d hi hu
  have hp : 0 < roots d x := sqrt_pos.mpr hd
  have hr : roots d x ^ 2 = den d x := sq_sqrt hd.le
  have hn : 0 ≤ bern u f := sum_nonneg (s:=univ) fun i _ => mul_nonneg (basis_nn hu i) (Nat.cast_nonneg (f i))
  change (bern u f - (E:ℝ))^2 * ((M:ℝ)*den d x) ≤ (U:ℝ)^2*M ∧
    (U:ℝ)^2*M ≤ (bern u f + E)^2 * ((M:ℝ)*den d x) at ht
  norm_num [M,E,U] at ht
  have lo : (bern u f - 280)*roots d x ≤ 2^26 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,hr]
    linarith only [ht.1]
  have up : (2:ℝ)^26 ≤ (bern u f + 280)*roots d x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hr]
    linarith only [ht.2]
  exact abs_le.mpr ⟨by linarith only [(le_div_iff₀ hp).mpr lo],
    by linarith only [(div_le_iff₀ hp).mpr up]⟩

end T22.Price.Chart.Fit.Side
