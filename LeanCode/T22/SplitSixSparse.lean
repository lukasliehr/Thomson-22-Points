import T22.SplitSevenStep
import T22.SplitSixSkip0
import T22.SplitSixSkip364
import T22.SplitSixSkip728
import T22.SplitSixSkip1092
import T22.SplitSixSkip1456
import T22.SplitSixSkip1820
import T22.SplitSixSkip2184
import T22.SplitSixSkip2548
import T22.SplitSixSkip2912
import T22.SplitSixSkip3276
import T22.SplitSixSkip3640

/-! The selected six-four parents have no possible next split.
The first four coordinates of the residual search do not change. -/
noncomputable section
namespace T22.Split.Three
open Layers Rank.Labels

theorem sixNoNext : Slice sixEmpty emptySix 18 0 4006 :=
  (Slice.join (Slice.join (Slice.join sixRange0 sixRange364) (Slice.join sixRange728 (Slice.join sixRange1092 sixRange1456))) (Slice.join (Slice.join sixRange1820 (Slice.join sixRange2184 sixRange2548)) (Slice.join sixRange2912 (Slice.join sixRange3276 sixRange3640))))

def Dormant (j : ℕ) : Prop := ∃ k < 4006, sixAt k = j

theorem Dormant.plan {j : ℕ} (h : Dormant j) : Plan 18 (flat18.row j) :=
  let ⟨k,hk,e⟩ := h
  have f : sixEmpty.row k = flat18.row j :=
    (show sixEmpty.row k = dense18.row (sixAt k) from rfl).trans
      (by rw [dense18_eq,e])
  have none : Visits 19 emptySix.list :=
    fun _ hm => False.elim (by simp [Flat.list,emptySix] at hm)
  f ▸ (show Plan 18 (sixEmpty.row k) from
    Plan.go (by decide) _ (.inr (sixNoNext k (Nat.zero_le _) hk)) none)

structure Future (stop lim size count : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Layers.Budget (edge (flat17.row j)) 18 → Plan 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j → ¬ SaturatedAt count j → ¬ Dormant j →
    Layers.Budget (edge (flat18.row j)) 19 → Plan 18 (flat18.row j)

theorem Future.merge {stop lim size count : ℕ} (h : Future stop lim size count) :
    Residues stop lim size count :=
  ⟨h.input,fun j jl ju a b c d => Classical.byCases (p:=Dormant j)
    (fun ok _ => ok.plan) (h.output j jl ju a b c d)⟩

end T22.Split.Three
#print axioms T22.Split.Three.Future.merge
