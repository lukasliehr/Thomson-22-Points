import T22.RankMarkedBatch
import T22.RankMarkedRun22

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked22 {Y : Config} (s : Moment.Marked.Setup Y witness22.q witness22.word)
    (f : Forced Y witness22.q witness22.word) :
    ∀ i j k : Label, i < j → j < k →
      witness22.credit i j k ≤ tri (witness22.forms.roots Y) (witness22.forms.shares Y) i j k +
        Q bank22 witness22.word Y i j k +
        (if Strong.face witness22.q i j k then eval (triple witness22.word Y i j k)
          (extra22.poly witness22.q witness22.word i j k (split Y i j k)) else 0) :=
  batch_bound rows22 batch_blank22 batch_scan22 s f

#print axioms checked22
end T22.Labelled.Seal.Marked
