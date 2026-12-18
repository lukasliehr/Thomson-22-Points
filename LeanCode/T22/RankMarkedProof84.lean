import T22.RankMarkedBatch
import T22.RankMarkedRun84

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked84 {Y : Config} (s : Moment.Marked.Setup Y witness84.q witness84.word)
    (f : Forced Y witness84.q witness84.word) :
    ∀ i j k : Label, i < j → j < k →
      witness84.credit i j k ≤ tri (witness84.forms.roots Y) (witness84.forms.shares Y) i j k +
        Q bank84 witness84.word Y i j k +
        (if Strong.face witness84.q i j k then eval (triple witness84.word Y i j k)
          (extra84.poly witness84.q witness84.word i j k (split Y i j k)) else 0) :=
  batch_bound rows84 batch_blank84 batch_scan84 s f

#print axioms checked84
end T22.Labelled.Seal.Marked
