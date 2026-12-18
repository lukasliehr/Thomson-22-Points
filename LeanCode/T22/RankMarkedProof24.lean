import T22.RankMarkedBatch
import T22.RankMarkedRun24

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked24 {Y : Config} (s : Moment.Marked.Setup Y witness24.q witness24.word)
    (f : Forced Y witness24.q witness24.word) :
    ∀ i j k : Label, i < j → j < k →
      witness24.credit i j k ≤ tri (witness24.forms.roots Y) (witness24.forms.shares Y) i j k +
        Q bank24 witness24.word Y i j k +
        (if Strong.face witness24.q i j k then eval (triple witness24.word Y i j k)
          (extra24.poly witness24.q witness24.word i j k (split Y i j k)) else 0) :=
  batch_bound rows24 batch_blank24 batch_scan24 s f

#print axioms checked24
end T22.Labelled.Seal.Marked
