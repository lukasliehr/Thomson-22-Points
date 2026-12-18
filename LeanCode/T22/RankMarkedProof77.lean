import T22.RankMarkedBatch
import T22.RankMarkedRun77

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked77 {Y : Config} (s : Moment.Marked.Setup Y witness77.q witness77.word)
    (f : Forced Y witness77.q witness77.word) :
    ∀ i j k : Label, i < j → j < k →
      witness77.credit i j k ≤ tri (witness77.forms.roots Y) (witness77.forms.shares Y) i j k +
        Q bank77 witness77.word Y i j k +
        (if Strong.face witness77.q i j k then eval (triple witness77.word Y i j k)
          (extra77.poly witness77.q witness77.word i j k (split Y i j k)) else 0) :=
  batch_bound rows77 batch_blank77 batch_scan77 s f

#print axioms checked77
end T22.Labelled.Seal.Marked
