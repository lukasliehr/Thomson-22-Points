import T22.RankMarkedBatch
import T22.RankMarkedRun15

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked15 {Y : Config} (s : Moment.Marked.Setup Y witness15.q witness15.word)
    (f : Forced Y witness15.q witness15.word) :
    ∀ i j k : Label, i < j → j < k →
      witness15.credit i j k ≤ tri (witness15.forms.roots Y) (witness15.forms.shares Y) i j k +
        Q bank15 witness15.word Y i j k +
        (if Strong.face witness15.q i j k then eval (triple witness15.word Y i j k)
          (extra15.poly witness15.q witness15.word i j k (split Y i j k)) else 0) :=
  batch_bound rows15 batch_blank15 batch_scan15 s f

#print axioms checked15
end T22.Labelled.Seal.Marked
