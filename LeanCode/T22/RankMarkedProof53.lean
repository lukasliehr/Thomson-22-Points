import T22.RankMarkedBatch
import T22.RankMarkedRun53

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked53 {Y : Config} (s : Moment.Marked.Setup Y witness53.q witness53.word)
    (f : Forced Y witness53.q witness53.word) :
    ∀ i j k : Label, i < j → j < k →
      witness53.credit i j k ≤ tri (witness53.forms.roots Y) (witness53.forms.shares Y) i j k +
        Q bank53 witness53.word Y i j k +
        (if Strong.face witness53.q i j k then eval (triple witness53.word Y i j k)
          (extra53.poly witness53.q witness53.word i j k (split Y i j k)) else 0) :=
  batch_bound rows53 batch_blank53 batch_scan53 s f

#print axioms checked53
end T22.Labelled.Seal.Marked
