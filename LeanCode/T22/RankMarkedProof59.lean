import T22.RankMarkedBatch
import T22.RankMarkedRun59

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked59 {Y : Config} (s : Moment.Marked.Setup Y witness59.q witness59.word)
    (f : Forced Y witness59.q witness59.word) :
    ∀ i j k : Label, i < j → j < k →
      witness59.credit i j k ≤ tri (witness59.forms.roots Y) (witness59.forms.shares Y) i j k +
        Q bank59 witness59.word Y i j k +
        (if Strong.face witness59.q i j k then eval (triple witness59.word Y i j k)
          (extra59.poly witness59.q witness59.word i j k (split Y i j k)) else 0) :=
  batch_bound rows59 batch_blank59 batch_scan59 s f

#print axioms checked59
end T22.Labelled.Seal.Marked
