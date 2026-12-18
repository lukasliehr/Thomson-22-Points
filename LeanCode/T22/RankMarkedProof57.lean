import T22.RankMarkedBatch
import T22.RankMarkedRun57

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked57 {Y : Config} (s : Moment.Marked.Setup Y witness57.q witness57.word)
    (f : Forced Y witness57.q witness57.word) :
    ∀ i j k : Label, i < j → j < k →
      witness57.credit i j k ≤ tri (witness57.forms.roots Y) (witness57.forms.shares Y) i j k +
        Q bank57 witness57.word Y i j k +
        (if Strong.face witness57.q i j k then eval (triple witness57.word Y i j k)
          (extra57.poly witness57.q witness57.word i j k (split Y i j k)) else 0) :=
  batch_bound rows57 batch_blank57 batch_scan57 s f

#print axioms checked57
end T22.Labelled.Seal.Marked
