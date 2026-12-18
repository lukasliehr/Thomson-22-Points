import T22.RankMarkedBatch
import T22.RankMarkedRun106

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked106 {Y : Config} (s : Moment.Marked.Setup Y witness106.q witness106.word)
    (f : Forced Y witness106.q witness106.word) :
    ∀ i j k : Label, i < j → j < k →
      witness106.credit i j k ≤ tri (witness106.forms.roots Y) (witness106.forms.shares Y) i j k +
        Q bank106 witness106.word Y i j k +
        (if Strong.face witness106.q i j k then eval (triple witness106.word Y i j k)
          (extra106.poly witness106.q witness106.word i j k (split Y i j k)) else 0) :=
  batch_bound rows106 batch_blank106 batch_scan106 s f

#print axioms checked106
end T22.Labelled.Seal.Marked
