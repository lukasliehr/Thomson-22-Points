import T22.RankMarkedBatch
import T22.RankMarkedRun69

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked69 {Y : Config} (s : Moment.Marked.Setup Y witness69.q witness69.word)
    (f : Forced Y witness69.q witness69.word) :
    ∀ i j k : Label, i < j → j < k →
      witness69.credit i j k ≤ tri (witness69.forms.roots Y) (witness69.forms.shares Y) i j k +
        Q bank69 witness69.word Y i j k +
        (if Strong.face witness69.q i j k then eval (triple witness69.word Y i j k)
          (extra69.poly witness69.q witness69.word i j k (split Y i j k)) else 0) :=
  batch_bound rows69 batch_blank69 batch_scan69 s f

#print axioms checked69
end T22.Labelled.Seal.Marked
