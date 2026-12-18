import T22.SiteAll
import T22.SiteKernel
import T22.RankFour

/-! Each vertex contributes one two-bit choice. The estimate has no
per-graph matrix, no assumptions on the search, and no upper-energy
hypothesis besides the one already present in State. -/
namespace T22.Site

theorem eliminate {Y : Config} {q x : Nat} (hy : Census.State Y q)
    (hp : passed q x = true) : False :=
  (exclusion table hy.minimal.1 hy.toMesh (Census.rank_spectral hy _) hp).not_ge hy.bound

end T22.Site
#print axioms T22.Site.eliminate
