import T22.RankMarkedBatch
import T22.RankMarkedRun43

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked43 {Y : Config} (s : Moment.Marked.Setup Y witness43.q witness43.word)
    (f : Forced Y witness43.q witness43.word) :
    ∀ i j k : Label, i < j → j < k →
      witness43.credit i j k ≤ tri (witness43.forms.roots Y) (witness43.forms.shares Y) i j k +
        Q bank43 witness43.word Y i j k +
        (if Strong.face witness43.q i j k then eval (triple witness43.word Y i j k)
          (extra43.poly witness43.q witness43.word i j k (split Y i j k)) else 0) :=
  batch_bound rows43 batch_blank43 batch_scan43 s f

#print axioms checked43
end T22.Labelled.Seal.Marked
