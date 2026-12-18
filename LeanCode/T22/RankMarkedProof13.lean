import T22.RankMarkedBatch
import T22.RankMarkedRun13

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked13 {Y : Config} (s : Moment.Marked.Setup Y witness13.q witness13.word)
    (f : Forced Y witness13.q witness13.word) :
    ∀ i j k : Label, i < j → j < k →
      witness13.credit i j k ≤ tri (witness13.forms.roots Y) (witness13.forms.shares Y) i j k +
        Q bank13 witness13.word Y i j k +
        (if Strong.face witness13.q i j k then eval (triple witness13.word Y i j k)
          (extra13.poly witness13.q witness13.word i j k (split Y i j k)) else 0) :=
  batch_bound rows13 batch_blank13 batch_scan13 s f

#print axioms checked13
end T22.Labelled.Seal.Marked
