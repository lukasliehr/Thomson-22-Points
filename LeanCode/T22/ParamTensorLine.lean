import T22.ParamTensorStripe

/-! The real line calculation uses the two degree-five binomial
identities. Rounding each intermediate average downward preserves a
lower bound because all interpolation weights are nonnegative. -/
noncomputable section
namespace T22.Price.Chart.Tri.Cut
open CAP Finset
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

def avg (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,j => f j
  | k+1,j => (avg f k j + avg f k (j+1))/2

def atSlot (x i : ℕ) := (slot 64 x i:ℝ) - 2^63

theorem tier_le {s p : ℕ} (h : Track s p) (x : ℕ) (k j : ℕ) (hk : k+j < 6) :
    atSlot (tier s x k) (p+s*j) ≤ avg (fun i => atSlot x (p+s*i)) k j := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih =>
    have h₀ := ih j (by omega)
    have h₁ := ih (j+1) (by omega)
    rw [Nat.mul_succ,← add_assoc] at h₁
    let v := tier s x k
    let i := p+s*j
    have hi : i < 216 := (h ⟨j,by omega⟩).1
    have hh : 2*slot 64 (step s v) i ≤ slot 64 v i + slot 64 v (i+s) := by
      rw [step_slot _ _ _ hi]
      omega
    have he : 2*(slot 64 (step s v) i:ℝ) ≤ (slot 64 v i:ℝ) + slot 64 v (i+s) :=
      by exact_mod_cast hh
    rw [avg,tier]
    simp only [atSlot] at h₀ h₁ ⊢
    unfold i v at he
    linear_combination (h₀ + h₁ + he) / 2

theorem first_half (f : ℕ → ℝ) (u : ℝ) :
    Fit.eval₁ u (fun i => avg f i.val 0) =
      Fit.eval₁ (u/2) (fun i => f i.val) := by
  norm_num [Fit.eval₁,Fit.basis,Fin.sum_univ_succ,Nat.choose,avg]
  ring

theorem last_half (f : ℕ → ℝ) (u : ℝ) :
    Fit.eval₁ u (fun i => avg f (5-i.val) i.val) =
      Fit.eval₁ ((u+1)/2) (fun i => f i.val) := by
  norm_num [Fit.eval₁,Fit.basis,Fin.sum_univ_succ,Nat.choose,avg]
  ring

theorem mono {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) {a b : Input → ℝ}
    (h : ∀ i, a i ≤ b i) : Fit.eval₁ u a ≤ Fit.eval₁ u b :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Fit.basis_nn hu i)

def child (r : Bool) (s x : ℕ) := if r then up s x else low s x
def place (r : Bool) (u : ℝ) := if r then (u+1)/2 else u/2

theorem line {s p : ℕ} (h : Track s p) (x : ℕ) (r : Bool)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Fit.eval₁ u (fun j => atSlot (child r s x) (p+s*j.val)) ≤
      Fit.eval₁ (place r u) (fun j => atSlot x (p+s*j.val)) := by
  cases r with
  | false =>
    refine le_trans ?_ (first_half (fun i => atSlot x (p+s*i)) u).le
    apply mono hu
    intro j
    rw [child,if_neg Bool.false_ne_true,atSlot,low_slot h]
    simpa only [mul_zero,add_zero,atSlot] using tier_le h x j.val 0 (by omega)
  | true =>
    refine le_trans ?_ (last_half (fun i => atSlot x (p+s*i)) u).le
    apply mono hu
    intro j
    rw [child,if_pos rfl,atSlot,up_slot h]
    exact tier_le h x _ _ (by omega)

theorem halves_cover {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ (r : Bool) (u : ℝ), u ∈ Set.Icc (0:ℝ) 1 ∧ place r u = t := by
  by_cases h : t ≤ 1/2
  · exact ⟨false,2*t,⟨by linarith only [ht.1],by linarith only [h]⟩,by simp [place]⟩
  · exact ⟨true,2*t-1,⟨by linarith only [h],by linarith only [ht.2]⟩,by simp [place]⟩

end T22.Price.Chart.Tri.Cut
