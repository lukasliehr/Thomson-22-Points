import T22.ChartSideChecks

/-! The scalar comparison squares the interpolant at two offsets.
Multiplying the two degree-five factors and a linear denominator
produces a homogeneous degree-eleven Bernstein enclosure. -/
noncomputable section
namespace T22.Price.Chart.Fit.Side
open Finset

def bern (u : ℝ) (f : Vect) := eval₁ u (fun i => (f i:ℝ))
def power (u : ℝ) (n k : ℕ) := u^k*(1-u)^(n-k)

theorem normalized (u : ℝ) :
    ∑ i : Fin 12, power u 11 i.val * Nat.choose 11 i.val = 1 := by
  have h := add_pow u (1-u) 11
  rw [show u+(1-u)=1 by ring,one_pow] at h
  simpa only [power,← Fin.sum_univ_eq_sum_range] using! h.symm

theorem multiply (u : ℝ) (i j : Fin 6) (c : Fin 2) :
    power u 11 (i.val+j.val+c.val) =
      power u 5 i.val * power u 5 j.val * power u 1 c.val := by
  rw [power,power,power,power,show 11-(i.val+j.val+c.val)=(5-i.val)+(5-j.val)+(1-c.val) by omega,
    pow_add,pow_add,pow_add,pow_add]; ring

theorem reorder {ι κ ν σ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype σ]
    (f : ι → κ → ν → σ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ j, ∑ k, ∑ l, ∑ i, f i j k l := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem extract (b f : Vect) (d : Bool) (u : ℝ) :
    (∑ m : Fin 12, power u 11 m.val * (core b f d m:ℝ)) =
      (bern u f)^2 * (∑ c : Fin 2, power u 1 c.val * (factor b d c:ℝ)) := by
  conv_lhs => simp only [core,Nat.cast_sum,mul_sum]
  rw [reorder]
  unfold bern eval₁
  rw [sq,sum_mul,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum _ _ (basis u i * (f i:ℝ)),sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  let m : Fin 12 := ⟨i.val+j.val+c.val,by omega⟩
  rw [sum_eq_single_of_mem m (mem_univ _)]
  · rw [if_pos rfl,multiply]
    simp only [Nat.cast_mul,basis,power]; ring
  · intro n _ ne
    have hn : i.val+j.val+c.val ≠ n.val := fun e => ne (Fin.ext e.symm)
    rw [if_neg hn,Nat.cast_zero,mul_zero]

theorem compare {a b : Fin 12 → ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, a i ≤ b i) :
    (∑ i, power u 11 i.val * (a i:ℝ)) ≤ ∑ i, power u 11 i.val * (b i:ℝ) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h i))
    (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))

theorem exact_const (u : ℝ) :
    (∑ i : Fin 12, power u 11 i.val * ((Nat.choose 11 i.val * U^2 * M:ℕ):ℝ)) = (U:ℝ)^2*M := by
  simp only [Nat.cast_mul,Nat.cast_pow,←mul_assoc,←sum_mul,normalized,one_mul]

theorem bern_low (u : ℝ) (f : Vect) (h : ∀ i, E ≤ f i) :
    bern u (fun i => f i-E) = bern u f - E := by
  simp only [bern,eval₁,Nat.cast_sub (h _),mul_sub,sum_sub_distrib,← sum_mul,sum_one,one_mul]

theorem bern_up (u : ℝ) (f : Vect) :
    bern u (fun i => f i+E) = bern u f + E := by
  simp only [bern,eval₁,Nat.cast_add,mul_add,sum_add_distrib,← sum_mul,sum_one,one_mul]

theorem bounds {b f : Vect} {d : Bool} (h : scalar b f d) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    let r := (1-u)*(factor b d 0:ℝ) + u*(factor b d 1:ℝ)
    (bern u f - E)^2*r ≤ (U:ℝ)^2*M ∧ (U:ℝ)^2*M ≤ (bern u f+E)^2*r := by
  have h₁ := compare hu h.2.2.1
  have h₂ := compare hu h.2.2.2
  rw [extract,exact_const,bern_low _ _ (fun i => (h.2.1 i).1)] at h₁
  rw [exact_const,extract,bern_up] at h₂
  have t : (∑ c : Fin 2, power u 1 c.val * (factor b d c:ℝ)) =
      (1-u)*(factor b d 0:ℝ) + u*(factor b d 1:ℝ) := by
    simp [Fin.sum_univ_succ,power]
  rw [t] at h₁ h₂
  exact ⟨h₁,h₂⟩

end T22.Price.Chart.Fit.Side
