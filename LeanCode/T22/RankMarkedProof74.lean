import T22.RankMarkedBatch
import T22.RankMarkedRun74

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked74 {Y : Config} (s : Moment.Marked.Setup Y witness74.q witness74.word)
    (f : Forced Y witness74.q witness74.word) :
    ∀ i j k : Label, i < j → j < k →
      witness74.credit i j k ≤ tri (witness74.forms.roots Y) (witness74.forms.shares Y) i j k +
        Q bank74 witness74.word Y i j k +
        (if Strong.face witness74.q i j k then eval (triple witness74.word Y i j k)
          (extra74.poly witness74.q witness74.word i j k (split Y i j k)) else 0) :=
  batch_bound rows74 batch_blank74 batch_scan74 s f

#print axioms checked74
end T22.Labelled.Seal.Marked
