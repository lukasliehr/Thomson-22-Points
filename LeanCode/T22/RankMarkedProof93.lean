import T22.RankMarkedBatch
import T22.RankMarkedRun93

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked93 {Y : Config} (s : Moment.Marked.Setup Y witness93.q witness93.word)
    (f : Forced Y witness93.q witness93.word) :
    ∀ i j k : Label, i < j → j < k →
      witness93.credit i j k ≤ tri (witness93.forms.roots Y) (witness93.forms.shares Y) i j k +
        Q bank93 witness93.word Y i j k +
        (if Strong.face witness93.q i j k then eval (triple witness93.word Y i j k)
          (extra93.poly witness93.q witness93.word i j k (split Y i j k)) else 0) :=
  batch_bound rows93 batch_blank93 batch_scan93 s f

#print axioms checked93
end T22.Labelled.Seal.Marked
