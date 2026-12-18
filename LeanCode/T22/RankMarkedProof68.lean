import T22.RankMarkedBatch
import T22.RankMarkedRun68

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked68 {Y : Config} (s : Moment.Marked.Setup Y witness68.q witness68.word)
    (f : Forced Y witness68.q witness68.word) :
    ∀ i j k : Label, i < j → j < k →
      witness68.credit i j k ≤ tri (witness68.forms.roots Y) (witness68.forms.shares Y) i j k +
        Q bank68 witness68.word Y i j k +
        (if Strong.face witness68.q i j k then eval (triple witness68.word Y i j k)
          (extra68.poly witness68.q witness68.word i j k (split Y i j k)) else 0) :=
  batch_bound rows68 batch_blank68 batch_scan68 s f

#print axioms checked68
end T22.Labelled.Seal.Marked
