import T22.RankMarkedBatch
import T22.RankMarkedRun56

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked56 {Y : Config} (s : Moment.Marked.Setup Y witness56.q witness56.word)
    (f : Forced Y witness56.q witness56.word) :
    ∀ i j k : Label, i < j → j < k →
      witness56.credit i j k ≤ tri (witness56.forms.roots Y) (witness56.forms.shares Y) i j k +
        Q bank56 witness56.word Y i j k +
        (if Strong.face witness56.q i j k then eval (triple witness56.word Y i j k)
          (extra56.poly witness56.q witness56.word i j k (split Y i j k)) else 0) :=
  batch_bound rows56 batch_blank56 batch_scan56 s f

#print axioms checked56
end T22.Labelled.Seal.Marked
