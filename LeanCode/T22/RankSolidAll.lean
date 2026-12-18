import T22.RankSolidBridge
import T22.RankSolidRows
import T22.RankSolidRuns

namespace T22.Labelled.Seal
open CAP.ThreePoint Unordered

theorem solid_ascending {Y : Config} (hs : Census.State Y solid.q)
    (hp : Price.Compatible Y solid.q) (hf : Census.Full Y solid.q)
    (hn : Packed.Bern.Nonedges Y solid.q) :
    ∀ i j k : Label, i < j → j < k →
      solid.credit i j k ≤ tri (solid.forms.roots Y) (solid.forms.shares Y) i j k +
        bonus solid.q Y Moment.Solid.signs i j k + Moment.QuadCharge.Q Y i j k :=
  fun i j k ij jk => solid.solid_sound solid_rows solid_graph hs hf (inBox hs hp hf hn)
    ij jk (stage_ok solid_checked i j k ij jk)

#print axioms solid_ascending
end T22.Labelled.Seal
