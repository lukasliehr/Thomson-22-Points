import T22.RankMarkedBatch
import T22.RankMarkedRun8

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked8 {Y : Config} (s : Moment.Marked.Setup Y witness8.q witness8.word)
    (f : Forced Y witness8.q witness8.word) :
    ∀ i j k : Label, i < j → j < k →
      witness8.credit i j k ≤ tri (witness8.forms.roots Y) (witness8.forms.shares Y) i j k +
        Q bank8 witness8.word Y i j k +
        (if Strong.face witness8.q i j k then eval (triple witness8.word Y i j k)
          (extra8.poly witness8.q witness8.word i j k (split Y i j k)) else 0) :=
  batch_bound rows8 batch_blank8 batch_scan8 s f

#print axioms checked8
end T22.Labelled.Seal.Marked
