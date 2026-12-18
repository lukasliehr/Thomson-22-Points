import T22.RankMarkedBatch
import T22.RankMarkedRun105

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked105 {Y : Config} (s : Moment.Marked.Setup Y witness105.q witness105.word)
    (f : Forced Y witness105.q witness105.word) :
    ∀ i j k : Label, i < j → j < k →
      witness105.credit i j k ≤ tri (witness105.forms.roots Y) (witness105.forms.shares Y) i j k +
        Q bank105 witness105.word Y i j k +
        (if Strong.face witness105.q i j k then eval (triple witness105.word Y i j k)
          (extra105.poly witness105.q witness105.word i j k (split Y i j k)) else 0) :=
  batch_bound rows105 batch_blank105 batch_scan105 s f

#print axioms checked105
end T22.Labelled.Seal.Marked
