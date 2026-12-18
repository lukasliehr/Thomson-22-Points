import T22.State
import T22.RefDomain
import T22.LocalBoost

/-! Apply the graph6 permutation before testing the labelled penalty.
All statements about nonedges use counts on exactly the same graph. -/
noncomputable section
namespace T22.Census
open Rank.Labels
open scoped RealInnerProductSpace

theorem no_common {i j : Vertex}
    (h : ¬ ∃ k, Face.edge i k = true ∧ Face.edge j k = true) :
    Rank.common refCode (refPerm i) (refPerm j) = 0 :=
  have hempty : Rank.neighbors refCode (refPerm i) ∩ Rank.neighbors refCode (refPerm j) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
      let ⟨a,b⟩ := Finset.mem_inter.mp hk
      have ee (v : Vertex) : edge refCode (refPerm v) k = Face.edge v (refPerm.symm k) :=
        (congrArg (edge refCode (refPerm v)) (refPerm.apply_symm_apply k)).symm.trans (refGraph _ _)
      h ⟨refPerm.symm k, (ee i).symm.trans (Finset.mem_filter.mp a).2,
        (ee j).symm.trans (Finset.mem_filter.mp b).2⟩
  (Rank.common_card _ _ _).symm.trans (Finset.card_eq_zero.mpr hempty)

theorem domain {Y : Config} (h : State Y refCode) (f : Full Y refCode) :
    Reference.Domain (Y ∘ refPerm) :=
  fun i j e =>
    have ne := refPerm.injective.ne e.ne
    have hh : Bounds (edge refCode (refPerm i) (refPerm j))
        (min (Rank.degree refCode (refPerm i)) (Rank.degree refCode (refPerm j)))
        (Rank.common refCode (refPerm i) (refPerm j)) ⟪Y (refPerm i),Y (refPerm j)⟫ :=
      (lt_or_gt_of_ne ne).elim (ordered h.toMesh _ _) (fun l => by
        rw [Rank.edge_swap, min_comm, Rank.common_swap, real_inner_comm]
        exact ordered h.toMesh _ _ l)
    ⟨fun he => ⟨f _ _ ((refGraph i j).trans he), h.cap _ _ ne⟩,
     fun he => hh.upper ((refGraph i j).trans he),
     fun hk he => hh.zero ((refGraph i j).trans he) (no_common hk)⟩

def PenaltyClaim : Prop :=
  ∀ s, Candidate s → ∀ Y, admissible Y → Reference.Domain Y → Local.Comparison (P s) Y

theorem reference_case (hp : PenaltyClaim) {s : ℝ} (hs : Candidate s)
    {Y : Config} (h : State Y refCode) (f : Full Y refCode) :
    congruent Y (P s) :=
  have hm := h.minimal.relabel refPerm
  have he := hm.2 _ hs.valid
  unlabel (σ := refPerm) (Boost.comparison_rigidity hs.crit hs.lo hs.hi hs.valid hm.1 he
    (he.trans hs.sublevel.le) (hp _ hs _ hm.1 (domain h f)))

end T22.Census
