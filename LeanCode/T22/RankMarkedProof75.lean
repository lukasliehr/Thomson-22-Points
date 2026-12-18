import T22.RankMarkedBatch
import T22.RankMarkedRun75

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked75 {Y : Config} (s : Moment.Marked.Setup Y witness75.q witness75.word)
    (f : Forced Y witness75.q witness75.word) :
    ∀ i j k : Label, i < j → j < k →
      witness75.credit i j k ≤ tri (witness75.forms.roots Y) (witness75.forms.shares Y) i j k +
        Q bank75 witness75.word Y i j k +
        (if Strong.face witness75.q i j k then eval (triple witness75.word Y i j k)
          (extra75.poly witness75.q witness75.word i j k (split Y i j k)) else 0) :=
  batch_bound rows75 batch_blank75 batch_scan75 s f

#print axioms checked75
end T22.Labelled.Seal.Marked
