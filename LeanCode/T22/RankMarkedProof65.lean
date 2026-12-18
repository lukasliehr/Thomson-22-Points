import T22.RankMarkedBatch
import T22.RankMarkedRun65

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked65 {Y : Config} (s : Moment.Marked.Setup Y witness65.q witness65.word)
    (f : Forced Y witness65.q witness65.word) :
    ∀ i j k : Label, i < j → j < k →
      witness65.credit i j k ≤ tri (witness65.forms.roots Y) (witness65.forms.shares Y) i j k +
        Q bank65 witness65.word Y i j k +
        (if Strong.face witness65.q i j k then eval (triple witness65.word Y i j k)
          (extra65.poly witness65.q witness65.word i j k (split Y i j k)) else 0) :=
  batch_bound rows65 batch_blank65 batch_scan65 s f

#print axioms checked65
end T22.Labelled.Seal.Marked
