import T22.RankMarkedBatch
import T22.RankMarkedRun70

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked70 {Y : Config} (s : Moment.Marked.Setup Y witness70.q witness70.word)
    (f : Forced Y witness70.q witness70.word) :
    ∀ i j k : Label, i < j → j < k →
      witness70.credit i j k ≤ tri (witness70.forms.roots Y) (witness70.forms.shares Y) i j k +
        Q bank70 witness70.word Y i j k +
        (if Strong.face witness70.q i j k then eval (triple witness70.word Y i j k)
          (extra70.poly witness70.q witness70.word i j k (split Y i j k)) else 0) :=
  batch_bound rows70 batch_blank70 batch_scan70 s f

#print axioms checked70
end T22.Labelled.Seal.Marked
