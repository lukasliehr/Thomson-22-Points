import T22.SplitThirdStack

/-! Combine the order-17 verified interval, the first 2,048 complete
solutions of the order-18 subproblems, and the additional sparse indices.
Overlaps with the first 2,048 indices are consumed by the first branch. -/
noncomputable section
namespace T22.Split
open Drawing Layers Rank.Labels

structure Window (stop lim : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Layers.Budget (edge (flat17.row j)) 17 → Stars.Plan 17 (flat17.row j)
  output : ∀ j, 2048 ≤ j → j < lim → ¬ Discharged j →
    Layers.Budget (edge (flat18.row j)) 18 → Stars.Plan 18 (flat18.row j)

variable {stop lim : ℕ}

theorem Window.targets (h : Window stop lim) : Stars.Visits 18 (takeRows flat18 lim).list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    if u : j < 2048 then closed_two _ (List.mem_map.mpr ⟨j,List.mem_range.mpr u,e⟩)
    else e ▸ Classical.byCases (p:=Discharged j)
      (fun ok b => .old (discharged ok b).prune) (h.output j (le_of_not_gt u) (List.mem_range.mp hj))

theorem Window.plan (h : Window stop lim) (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop) :
    Stars.Visits 17 flat17.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ if u : j < stop then
      fun b => Stars.Plan.go (by decide) _
        (Or.inl (PruneOpens.ofOpens (pg j (Nat.zero_le _) u b.1))) h.targets
    else h.input j (le_of_not_gt u) (List.mem_range.mp hj)

theorem Window.cover (h : Window stop lim) (pg : Gate.Slice flat17 (takeRows flat18 lim) 17 0 stop)
    (T : Atlas) (q : ℕ) (elig : Eligible T q) (stack : Stack 22 (relation T))
    (cap : ∀ i, T.degree i ≤ 8) (four : T.fours ≤ 4) (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  Stars.from_visits priority17 (by decide) (by decide) (h.plan pg) T q elig stack cap four bound

end T22.Split
#print axioms T22.Split.Window.cover
