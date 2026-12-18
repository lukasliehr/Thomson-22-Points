import T22.RankMarkedBatch
import T22.RankMarkedRun80

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked80 {Y : Config} (s : Moment.Marked.Setup Y witness80.q witness80.word)
    (f : Forced Y witness80.q witness80.word) :
    ∀ i j k : Label, i < j → j < k →
      witness80.credit i j k ≤ tri (witness80.forms.roots Y) (witness80.forms.shares Y) i j k +
        Q bank80 witness80.word Y i j k +
        (if Strong.face witness80.q i j k then eval (triple witness80.word Y i j k)
          (extra80.poly witness80.q witness80.word i j k (split Y i j k)) else 0) :=
  batch_bound rows80 batch_blank80 batch_scan80 s f

#print axioms checked80
end T22.Labelled.Seal.Marked
