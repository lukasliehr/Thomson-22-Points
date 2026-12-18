import T22.RankMarkedBatch
import T22.RankMarkedRun46

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked46 {Y : Config} (s : Moment.Marked.Setup Y witness46.q witness46.word)
    (f : Forced Y witness46.q witness46.word) :
    ∀ i j k : Label, i < j → j < k →
      witness46.credit i j k ≤ tri (witness46.forms.roots Y) (witness46.forms.shares Y) i j k +
        Q bank46 witness46.word Y i j k +
        (if Strong.face witness46.q i j k then eval (triple witness46.word Y i j k)
          (extra46.poly witness46.q witness46.word i j k (split Y i j k)) else 0) :=
  batch_bound rows46 batch_blank46 batch_scan46 s f

#print axioms checked46
end T22.Labelled.Seal.Marked
