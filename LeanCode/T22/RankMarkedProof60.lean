import T22.RankMarkedBatch
import T22.RankMarkedRun60

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked60 {Y : Config} (s : Moment.Marked.Setup Y witness60.q witness60.word)
    (f : Forced Y witness60.q witness60.word) :
    ∀ i j k : Label, i < j → j < k →
      witness60.credit i j k ≤ tri (witness60.forms.roots Y) (witness60.forms.shares Y) i j k +
        Q bank60 witness60.word Y i j k +
        (if Strong.face witness60.q i j k then eval (triple witness60.word Y i j k)
          (extra60.poly witness60.q witness60.word i j k (split Y i j k)) else 0) :=
  batch_bound rows60 batch_blank60 batch_scan60 s f

#print axioms checked60
end T22.Labelled.Seal.Marked
