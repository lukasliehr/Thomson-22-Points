import T22.RankMarkedBatch
import T22.RankMarkedRun62

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked62 {Y : Config} (s : Moment.Marked.Setup Y witness62.q witness62.word)
    (f : Forced Y witness62.q witness62.word) :
    ∀ i j k : Label, i < j → j < k →
      witness62.credit i j k ≤ tri (witness62.forms.roots Y) (witness62.forms.shares Y) i j k +
        Q bank62 witness62.word Y i j k +
        (if Strong.face witness62.q i j k then eval (triple witness62.word Y i j k)
          (extra62.poly witness62.q witness62.word i j k (split Y i j k)) else 0) :=
  batch_bound rows62 batch_blank62 batch_scan62 s f

#print axioms checked62
end T22.Labelled.Seal.Marked
