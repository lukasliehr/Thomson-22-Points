import T22.RankMarkedBatch
import T22.RankMarkedRun40

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked40 {Y : Config} (s : Moment.Marked.Setup Y witness40.q witness40.word)
    (f : Forced Y witness40.q witness40.word) :
    ∀ i j k : Label, i < j → j < k →
      witness40.credit i j k ≤ tri (witness40.forms.roots Y) (witness40.forms.shares Y) i j k +
        Q bank40 witness40.word Y i j k +
        (if Strong.face witness40.q i j k then eval (triple witness40.word Y i j k)
          (extra40.poly witness40.q witness40.word i j k (split Y i j k)) else 0) :=
  batch_bound rows40 batch_blank40 batch_scan40 s f

#print axioms checked40
end T22.Labelled.Seal.Marked
