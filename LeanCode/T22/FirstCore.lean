import T22.HybridFast
import T22.SiteResult
import T22.RankEnvelope

/-! Each graph in the first rank pass is retained or excluded on its
entire domain. Both methods of exclusion have proved soundness. -/
namespace T22.Census.Hybrid
open Rank.Direct

def Complete := ∀ p ∈ pools, Proved p 0 p.size

theorem keep {q : ℕ} {Y : Config} (h : Covered q) (s : State Y q) : residual.has q :=
  h.elim id fun d => False.elim (d.elim
    (fun ⟨_,e⟩ => Site.eliminate s e)
    (fun ⟨x,w,e⟩ =>
      (exclusion (r := ⟨q,x,w⟩) (Row.sound e) Curve.envelope s.minimal.1
        (stationary_of_minimizes s.minimal) s.toMesh (rank_four Y q s)).not_ge
          (s.bound.trans (by norm_num [ceiling]))))

theorem retained (h : Complete) {Y : Config} {q : ℕ} (s : State Y q)
    (r : afterScalar q) : residual.has q :=
  let ⟨p,hp,i,hi,e⟩ := r
  have hc : Covered q := e ▸ h p hp i (Nat.zero_le _) (by simpa using hi) (e.symm ▸ s.toValidCounts)
  keep hc s

end T22.Census.Hybrid

#print axioms T22.Census.Hybrid.keep
