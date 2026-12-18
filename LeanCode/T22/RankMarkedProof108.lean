import T22.RankMarkedBatch
import T22.RankMarkedRun108

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked108 {Y : Config} (s : Moment.Marked.Setup Y witness108.q witness108.word)
    (f : Forced Y witness108.q witness108.word) :
    ∀ i j k : Label, i < j → j < k →
      witness108.credit i j k ≤ tri (witness108.forms.roots Y) (witness108.forms.shares Y) i j k +
        Q bank108 witness108.word Y i j k +
        (if Strong.face witness108.q i j k then eval (triple witness108.word Y i j k)
          (extra108.poly witness108.q witness108.word i j k (split Y i j k)) else 0) :=
  batch_bound rows108 batch_blank108 batch_scan108 s f

#print axioms checked108
end T22.Labelled.Seal.Marked
