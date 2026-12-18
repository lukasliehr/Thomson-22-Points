import T22.RankMarkedBatch
import T22.RankMarkedRun81

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked81 {Y : Config} (s : Moment.Marked.Setup Y witness81.q witness81.word)
    (f : Forced Y witness81.q witness81.word) :
    ∀ i j k : Label, i < j → j < k →
      witness81.credit i j k ≤ tri (witness81.forms.roots Y) (witness81.forms.shares Y) i j k +
        Q bank81 witness81.word Y i j k +
        (if Strong.face witness81.q i j k then eval (triple witness81.word Y i j k)
          (extra81.poly witness81.q witness81.word i j k (split Y i j k)) else 0) :=
  batch_bound rows81 batch_blank81 batch_scan81 s f

#print axioms checked81
end T22.Labelled.Seal.Marked
