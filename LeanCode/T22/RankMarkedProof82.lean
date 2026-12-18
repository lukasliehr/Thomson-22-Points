import T22.RankMarkedBatch
import T22.RankMarkedRun82

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked82 {Y : Config} (s : Moment.Marked.Setup Y witness82.q witness82.word)
    (f : Forced Y witness82.q witness82.word) :
    ∀ i j k : Label, i < j → j < k →
      witness82.credit i j k ≤ tri (witness82.forms.roots Y) (witness82.forms.shares Y) i j k +
        Q bank82 witness82.word Y i j k +
        (if Strong.face witness82.q i j k then eval (triple witness82.word Y i j k)
          (extra82.poly witness82.q witness82.word i j k (split Y i j k)) else 0) :=
  batch_bound rows82 batch_blank82 batch_scan82 s f

#print axioms checked82
end T22.Labelled.Seal.Marked
