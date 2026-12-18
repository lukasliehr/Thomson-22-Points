import T22.RankMarkedBatch
import T22.RankMarkedRun94

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked94 {Y : Config} (s : Moment.Marked.Setup Y witness94.q witness94.word)
    (f : Forced Y witness94.q witness94.word) :
    ∀ i j k : Label, i < j → j < k →
      witness94.credit i j k ≤ tri (witness94.forms.roots Y) (witness94.forms.shares Y) i j k +
        Q bank94 witness94.word Y i j k +
        (if Strong.face witness94.q i j k then eval (triple witness94.word Y i j k)
          (extra94.poly witness94.q witness94.word i j k (split Y i j k)) else 0) :=
  batch_bound rows94 batch_blank94 batch_scan94 s f

#print axioms checked94
end T22.Labelled.Seal.Marked
