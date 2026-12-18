import T22.RefOrbitCoverage

/-! One inserted edge in the specified orbit is sufficient. Count
the relabellings that put this witness on the distinguished pair. -/

noncomputable section
namespace T22.WeakOrbit
open Census Price.Stages Finset Rank.Labels
open scoped Classical

def size : Fin 4 → ℕ := ![12,12,24,12]
def hits (k : Fin 4) (e : Edge) (g : G) : ℕ :=
  if shift (marked k) g = e ∨ shift (marked k) g = e.swap then 1 else 0

def appearances (k : Fin 4) (e : Edge) :=
  ((List.finRange 24).map (hits k e)).sum

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 24000 in
theorem reached : ∀ i j : L, edge refCode i j = true →
    24 ≤ size (orbit i j) * appearances (orbit i j) (i,j) :=
  by decide +kernel

def indicator (k : Fin 4) (Y : Config) := if inserted Y (marked k) then (1:ℝ) else 0

def amount (k : Fin 4) (r : Group) : ℕ := if r.key = marked k then r.inputs.length else 0

def credit (k : Fin 4) (b : List Group) := (b.map (amount k)).sum

theorem projected_eq (Y : Config) (k : Fin 4) (b : List Group) (z : ℤ) :
    (b.map (Group.projected k z Y)).sum =
      wage z * ((credit k b:ℝ) * indicator k Y) := by
  have h (r : Group) : Group.projected k z Y r = wage z * ((amount k r : ℝ) * indicator k Y) := by
    by_cases he : r.key = marked k
    · simp only [Group.projected,amount,he,if_true,indicator]
      split <;> ring
    · simp [Group.projected,amount,he]
  rw [show Group.projected k z Y = fun r => wage z * ((amount k r : ℝ) * indicator k Y) from funext h]
  simp only [List.sum_map_mul_left,List.sum_map_mul_right]
  have e : ((credit k b:ℕ):ℝ) = (b.map (fun i => (amount k i : ℝ))).sum := by
    unfold credit
    induction b with
    | nil => simp
    | cons a l ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih]
  rw [e]

theorem count_estimate {k : Fin 4} {Y : Config} (h : First k Y)
    {n : ℕ} (hn : size k ≤ n) : 1 ≤ (n:ℝ) * mean Y (indicator k) := by
  obtain ⟨i,j,he,ht,ho⟩ := h.1
  have h₀ : 24 ≤ n * appearances k (i,j) :=
    (by rw [← ho]; exact reached i j he : 24 ≤ size k * appearances k (i,j)).trans (Nat.mul_le_mul_right _ hn)
  have h₁ : (24:ℝ) ≤ n * (appearances k (i,j) : ℝ) := by exact_mod_cast h₀
  have hh (g : G) : (hits k (i,j) g : ℝ) ≤ indicator k (Y ∘ sample g) := by
    unfold hits
    split
    · rename_i e
      have hv : inserted (Y ∘ sample g) (marked k) :=
        by change edge refCode (marked k).1 (marked k).2 = true ∧ t Y (shift (marked k) g) < _
           rw [(permutes g _ _).1]
           change edge refCode (shift (marked k) g).1 (shift (marked k) g).2 = true ∧ _
           rcases e with e|e
           · rw [e]; exact ⟨he,ht⟩
           · rw [e]
             exact ⟨(Rank.edge_swap _ _ _).trans he,(real_inner_comm _ _).trans_lt ht⟩
      rw [indicator,if_pos hv,Nat.cast_one]
    · unfold indicator; split <;> norm_num
  have hh' : (appearances k (i,j) : ℝ) ≤ ∑ g, indicator k (Y ∘ sample g) := by
    rw [appearances,← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,Nat.cast_sum]
    exact sum_le_sum fun g _ => hh g
  rw [mean,←mul_div_assoc]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<24)).mpr
    (by rw [one_mul]; exact h₁.trans (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)))

theorem credit_bound {k : Fin 4} {Y : Config} {z : ℤ} {b : List Group}
    (h : First k Y) (hn : size k ≤ credit k b) (hz : 0 ≤ z) :
    wage z ≤ mean Y (fun X => (b.map (Group.projected k z X)).sum) := by
  simp only [projected_eq,mean_mul]
  exact le_mul_of_one_le_right (by unfold wage; positivity) (count_estimate h hn)

end T22.WeakOrbit
