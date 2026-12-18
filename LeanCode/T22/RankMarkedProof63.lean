import T22.RankMarkedBatch
import T22.RankMarkedRun63

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked63 {Y : Config} (s : Moment.Marked.Setup Y witness63.q witness63.word)
    (f : Forced Y witness63.q witness63.word) :
    ∀ i j k : Label, i < j → j < k →
      witness63.credit i j k ≤ tri (witness63.forms.roots Y) (witness63.forms.shares Y) i j k +
        Q bank63 witness63.word Y i j k +
        (if Strong.face witness63.q i j k then eval (triple witness63.word Y i j k)
          (extra63.poly witness63.q witness63.word i j k (split Y i j k)) else 0) :=
  batch_bound rows63 batch_blank63 batch_scan63 s f

#print axioms checked63
end T22.Labelled.Seal.Marked
