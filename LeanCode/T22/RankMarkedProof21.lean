import T22.RankMarkedBatch
import T22.RankMarkedRun21

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked21 {Y : Config} (s : Moment.Marked.Setup Y witness21.q witness21.word)
    (f : Forced Y witness21.q witness21.word) :
    ∀ i j k : Label, i < j → j < k →
      witness21.credit i j k ≤ tri (witness21.forms.roots Y) (witness21.forms.shares Y) i j k +
        Q bank21 witness21.word Y i j k +
        (if Strong.face witness21.q i j k then eval (triple witness21.word Y i j k)
          (extra21.poly witness21.q witness21.word i j k (split Y i j k)) else 0) :=
  batch_bound rows21 batch_blank21 batch_scan21 s f

#print axioms checked21
end T22.Labelled.Seal.Marked
