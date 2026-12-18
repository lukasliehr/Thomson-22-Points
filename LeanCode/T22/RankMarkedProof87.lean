import T22.RankMarkedBatch
import T22.RankMarkedRun87

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked87 {Y : Config} (s : Moment.Marked.Setup Y witness87.q witness87.word)
    (f : Forced Y witness87.q witness87.word) :
    ∀ i j k : Label, i < j → j < k →
      witness87.credit i j k ≤ tri (witness87.forms.roots Y) (witness87.forms.shares Y) i j k +
        Q bank87 witness87.word Y i j k +
        (if Strong.face witness87.q i j k then eval (triple witness87.word Y i j k)
          (extra87.poly witness87.q witness87.word i j k (split Y i j k)) else 0) :=
  batch_bound rows87 batch_blank87 batch_scan87 s f

#print axioms checked87
end T22.Labelled.Seal.Marked
