import T22.RankMarkedBatch
import T22.RankMarkedRun95

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked95 {Y : Config} (s : Moment.Marked.Setup Y witness95.q witness95.word)
    (f : Forced Y witness95.q witness95.word) :
    ∀ i j k : Label, i < j → j < k →
      witness95.credit i j k ≤ tri (witness95.forms.roots Y) (witness95.forms.shares Y) i j k +
        Q bank95 witness95.word Y i j k +
        (if Strong.face witness95.q i j k then eval (triple witness95.word Y i j k)
          (extra95.poly witness95.q witness95.word i j k (split Y i j k)) else 0) :=
  batch_bound rows95 batch_blank95 batch_scan95 s f

#print axioms checked95
end T22.Labelled.Seal.Marked
