import T22.RankMarkedBatch
import T22.RankMarkedRun55

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked55 {Y : Config} (s : Moment.Marked.Setup Y witness55.q witness55.word)
    (f : Forced Y witness55.q witness55.word) :
    ∀ i j k : Label, i < j → j < k →
      witness55.credit i j k ≤ tri (witness55.forms.roots Y) (witness55.forms.shares Y) i j k +
        Q bank55 witness55.word Y i j k +
        (if Strong.face witness55.q i j k then eval (triple witness55.word Y i j k)
          (extra55.poly witness55.q witness55.word i j k (split Y i j k)) else 0) :=
  batch_bound rows55 batch_blank55 batch_scan55 s f

#print axioms checked55
end T22.Labelled.Seal.Marked
