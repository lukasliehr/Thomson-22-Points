import T22.SplitSkip
import T22.SplitCoverage

/-! The continuation now needs only the priority-selected splits.
The old checked prefix is reused. -/
noncomputable section
namespace T22.Split
open Drawing Layers Rank.Labels

theorem trace_plan {k n : ℕ} {source : List Graph} {H : AdjTable}
    (cover : PrefCovers k source) (closed : ∀ q ∈ source, Plan k q)
    (bound : 6 ≤ k) (der : Preferred n H) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) H ∧ Plan n t :=
  have start {m : ℕ} {G : AdjTable} (e : k = m) (p : Preferred m G) :
      ∃ t, Same (edge t) G ∧ Plan m t :=
    let ⟨t,ht,eq⟩ := cover _ (e.symm ▸ p)
    ⟨t,eq,e ▸ closed t ht⟩
  by
    induction der with
    | oct h => exact start (le_antisymm lo bound) (.oct h)
    | @contract n H u v a b c selected size prev ih =>
      exact if x : k ≤ n then
        let ⟨g,hg,checked⟩ := ih x (by omega)
        checked.advance hi (fun hp => c.selected selected hi size hg hp)
      else start (by omega) (.contract c selected size prev)

theorem end_plan {q : ℕ} (h : Plan 22 q) : Verified 22 q := by
  cases h with
  | endRow h => exact .endRow h
  | grow hn => omega

theorem covered_by_plan {k : ℕ} {source : List Graph}
    (cover : PrefCovers k source) (lo : 6 ≤ k) (hk : k ≤ 22)
    (closed : ∀ q ∈ source, Plan k q)
    (T : Atlas) (q : ℕ) (elig : Eligible T q)
    (stack : Stack 22 (relation T)) (bound : Rank.Scalar.net q ≤ 0) :
    ∃ g, Census.afterScalar g ∧ ∃ σ, Census.Iso q g σ :=
  let ⟨_,equiv,checked⟩ := trace_plan cover closed lo (prefer elig stack.linked) hk le_rfl
  final_match elig bound equiv (end_plan checked)
end T22.Split

