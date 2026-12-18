import T22.RankMarkedBatch
import T22.RankMarkedRun96

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked96 {Y : Config} (s : Moment.Marked.Setup Y witness96.q witness96.word)
    (f : Forced Y witness96.q witness96.word) :
    ∀ i j k : Label, i < j → j < k →
      witness96.credit i j k ≤ tri (witness96.forms.roots Y) (witness96.forms.shares Y) i j k +
        Q bank96 witness96.word Y i j k +
        (if Strong.face witness96.q i j k then eval (triple witness96.word Y i j k)
          (extra96.poly witness96.q witness96.word i j k (split Y i j k)) else 0) :=
  batch_bound rows96 batch_blank96 batch_scan96 s f

#print axioms checked96
end T22.Labelled.Seal.Marked
