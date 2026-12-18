import T22.ForceCntResum
import T22.ForceCntHt
import T22.ForceCntEdges
import T22.ForceCntWide
import T22.ForceCntTop
import T22.ForceCap

namespace T22.Force
open ForceCnt Drawing DrawingCounts

theorem counts {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615)
    {m f : ℕ} {M : Map (Fin m) (Fin f)} (h : Contacts Y M) (hd : Degrees Y)
    (K : Fan M) (fac : Facial Y M) : CountSums (stats h hd K) :=
  have hc : ForceCnt.Cap Y := fun i j hij => (cap ha hs hu i j hij).le
  ⟨ForceCnt.Data.sum_on_map preparedHt completeHt ha hs hc h hd K fac hd.upper,
   ForceCnt.Data.sum_on_map preparedEdges completeEdges ha hs hc h hd K fac hd.upper,
   fun _ => ForceCnt.Data.sum_on_map preparedWide completeWide ha hs hc h hd K fac hd.upper,
   ForceCnt.Data.sum_on_map preparedTop completeTop ha hs hc h hd K fac hd.upper⟩

end T22.Force
#print axioms T22.Force.counts
