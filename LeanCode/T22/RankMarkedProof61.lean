import T22.RankMarkedBatch
import T22.RankMarkedRun61

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked61 {Y : Config} (s : Moment.Marked.Setup Y witness61.q witness61.word)
    (f : Forced Y witness61.q witness61.word) :
    ∀ i j k : Label, i < j → j < k →
      witness61.credit i j k ≤ tri (witness61.forms.roots Y) (witness61.forms.shares Y) i j k +
        Q bank61 witness61.word Y i j k +
        (if Strong.face witness61.q i j k then eval (triple witness61.word Y i j k)
          (extra61.poly witness61.q witness61.word i j k (split Y i j k)) else 0) :=
  batch_bound rows61 batch_blank61 batch_scan61 s f

#print axioms checked61
end T22.Labelled.Seal.Marked
