import T22.RankMarkedBatch
import T22.RankMarkedRun66

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked66 {Y : Config} (s : Moment.Marked.Setup Y witness66.q witness66.word)
    (f : Forced Y witness66.q witness66.word) :
    ∀ i j k : Label, i < j → j < k →
      witness66.credit i j k ≤ tri (witness66.forms.roots Y) (witness66.forms.shares Y) i j k +
        Q bank66 witness66.word Y i j k +
        (if Strong.face witness66.q i j k then eval (triple witness66.word Y i j k)
          (extra66.poly witness66.q witness66.word i j k (split Y i j k)) else 0) :=
  batch_bound rows66 batch_blank66 batch_scan66 s f

#print axioms checked66
end T22.Labelled.Seal.Marked
