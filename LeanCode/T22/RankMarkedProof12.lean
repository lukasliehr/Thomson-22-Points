import T22.RankMarkedBatch
import T22.RankMarkedRun12

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked12 {Y : Config} (s : Moment.Marked.Setup Y witness12.q witness12.word)
    (f : Forced Y witness12.q witness12.word) :
    ∀ i j k : Label, i < j → j < k →
      witness12.credit i j k ≤ tri (witness12.forms.roots Y) (witness12.forms.shares Y) i j k +
        Q bank12 witness12.word Y i j k +
        (if Strong.face witness12.q i j k then eval (triple witness12.word Y i j k)
          (extra12.poly witness12.q witness12.word i j k (split Y i j k)) else 0) :=
  batch_bound rows12 batch_blank12 batch_scan12 s f

#print axioms checked12
end T22.Labelled.Seal.Marked
