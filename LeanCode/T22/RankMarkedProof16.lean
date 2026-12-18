import T22.RankMarkedBatch
import T22.RankMarkedRun16

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked16 {Y : Config} (s : Moment.Marked.Setup Y witness16.q witness16.word)
    (f : Forced Y witness16.q witness16.word) :
    ∀ i j k : Label, i < j → j < k →
      witness16.credit i j k ≤ tri (witness16.forms.roots Y) (witness16.forms.shares Y) i j k +
        Q bank16 witness16.word Y i j k +
        (if Strong.face witness16.q i j k then eval (triple witness16.word Y i j k)
          (extra16.poly witness16.q witness16.word i j k (split Y i j k)) else 0) :=
  batch_bound rows16 batch_blank16 batch_scan16 s f

#print axioms checked16
end T22.Labelled.Seal.Marked
