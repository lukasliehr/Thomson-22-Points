import T22.RankMarkedBatch
import T22.RankMarkedRun25

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked25 {Y : Config} (s : Moment.Marked.Setup Y witness25.q witness25.word)
    (f : Forced Y witness25.q witness25.word) :
    ∀ i j k : Label, i < j → j < k →
      witness25.credit i j k ≤ tri (witness25.forms.roots Y) (witness25.forms.shares Y) i j k +
        Q bank25 witness25.word Y i j k +
        (if Strong.face witness25.q i j k then eval (triple witness25.word Y i j k)
          (extra25.poly witness25.q witness25.word i j k (split Y i j k)) else 0) :=
  batch_bound rows25 batch_blank25 batch_scan25 s f

#print axioms checked25
end T22.Labelled.Seal.Marked
