import T22.SplitWindow
import T22.SplitDropData

/-! Additional order-18 subproblems whose direct marked-edge proofs
leave no successor. Each selected index is used as an actual bank
address. The list need not be trusted for correctness or completeness. -/
noncomputable section
namespace T22.Split
open Layers Rank.Labels

def Finished (size j : ℕ) : Prop := ∃ k < size, skipAt k = j

structure Unseen (stop lim size : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Layers.Budget (edge (flat17.row j)) 17 → Stars.Plan 17 (flat17.row j)
  output : ∀ j, 2048 ≤ j → j < lim → ¬ Discharged j → ¬ Finished size j →
    Layers.Budget (edge (flat18.row j)) 18 → Stars.Plan 18 (flat18.row j)

variable {stop lim size j : ℕ}

theorem Finished.plan (ht : Stars.Slice degreeSkip noResults 18 0 size)
    (h : Finished size j) : Stars.Plan 18 (flat18.row j) :=
  let ⟨k,hk,e⟩ := h
  have f : degreeSkip.row k = flat18.row j :=
    (show degreeSkip.row k = dense18.row (skipAt k) from rfl).trans
      (by rw [dense18_eq,e])
  have none : Stars.Visits 19 noResults.list :=
    fun _ hm => False.elim (by simp [Flat.list,noResults] at hm)
  f ▸ (show Stars.Plan 18 (degreeSkip.row k) from
    Stars.Plan.go (by decide) _ (.inr (ht k (Nat.zero_le _) hk)) none)

theorem Unseen.join (h : Unseen stop lim size)
    (ht : Stars.Slice degreeSkip noResults 18 0 size) : Window stop lim :=
  ⟨h.input,fun j lo hi prev => Classical.byCases (p:=Finished size j)
    (fun ok _ => ok.plan ht) (h.output j lo hi prev)⟩

end T22.Split
#print axioms T22.Split.Unseen.join
