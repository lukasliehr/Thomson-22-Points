import T22.RankMarkedBatch
import T22.RankMarkedRun97

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked97 {Y : Config} (s : Moment.Marked.Setup Y witness97.q witness97.word)
    (f : Forced Y witness97.q witness97.word) :
    ∀ i j k : Label, i < j → j < k →
      witness97.credit i j k ≤ tri (witness97.forms.roots Y) (witness97.forms.shares Y) i j k +
        Q bank97 witness97.word Y i j k +
        (if Strong.face witness97.q i j k then eval (triple witness97.word Y i j k)
          (extra97.poly witness97.q witness97.word i j k (split Y i j k)) else 0) :=
  batch_bound rows97 batch_blank97 batch_scan97 s f

#print axioms checked97
end T22.Labelled.Seal.Marked
