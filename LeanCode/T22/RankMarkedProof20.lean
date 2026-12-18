import T22.RankMarkedBatch
import T22.RankMarkedRun20

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked20 {Y : Config} (s : Moment.Marked.Setup Y witness20.q witness20.word)
    (f : Forced Y witness20.q witness20.word) :
    ∀ i j k : Label, i < j → j < k →
      witness20.credit i j k ≤ tri (witness20.forms.roots Y) (witness20.forms.shares Y) i j k +
        Q bank20 witness20.word Y i j k +
        (if Strong.face witness20.q i j k then eval (triple witness20.word Y i j k)
          (extra20.poly witness20.q witness20.word i j k (split Y i j k)) else 0) :=
  batch_bound rows20 batch_blank20 batch_scan20 s f

#print axioms checked20
end T22.Labelled.Seal.Marked
