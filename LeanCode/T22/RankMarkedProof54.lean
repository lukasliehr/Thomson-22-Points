import T22.RankMarkedBatch
import T22.RankMarkedRun54

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked54 {Y : Config} (s : Moment.Marked.Setup Y witness54.q witness54.word)
    (f : Forced Y witness54.q witness54.word) :
    ∀ i j k : Label, i < j → j < k →
      witness54.credit i j k ≤ tri (witness54.forms.roots Y) (witness54.forms.shares Y) i j k +
        Q bank54 witness54.word Y i j k +
        (if Strong.face witness54.q i j k then eval (triple witness54.word Y i j k)
          (extra54.poly witness54.q witness54.word i j k (split Y i j k)) else 0) :=
  batch_bound rows54 batch_blank54 batch_scan54 s f

#print axioms checked54
end T22.Labelled.Seal.Marked
