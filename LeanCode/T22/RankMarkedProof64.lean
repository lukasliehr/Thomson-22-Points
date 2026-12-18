import T22.RankMarkedBatch
import T22.RankMarkedRun64

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked64 {Y : Config} (s : Moment.Marked.Setup Y witness64.q witness64.word)
    (f : Forced Y witness64.q witness64.word) :
    ∀ i j k : Label, i < j → j < k →
      witness64.credit i j k ≤ tri (witness64.forms.roots Y) (witness64.forms.shares Y) i j k +
        Q bank64 witness64.word Y i j k +
        (if Strong.face witness64.q i j k then eval (triple witness64.word Y i j k)
          (extra64.poly witness64.q witness64.word i j k (split Y i j k)) else 0) :=
  batch_bound rows64 batch_blank64 batch_scan64 s f

#print axioms checked64
end T22.Labelled.Seal.Marked
