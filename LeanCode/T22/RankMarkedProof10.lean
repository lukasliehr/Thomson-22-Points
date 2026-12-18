import T22.RankMarkedBatch
import T22.RankMarkedRun10

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked10 {Y : Config} (s : Moment.Marked.Setup Y witness10.q witness10.word)
    (f : Forced Y witness10.q witness10.word) :
    ∀ i j k : Label, i < j → j < k →
      witness10.credit i j k ≤ tri (witness10.forms.roots Y) (witness10.forms.shares Y) i j k +
        Q bank10 witness10.word Y i j k +
        (if Strong.face witness10.q i j k then eval (triple witness10.word Y i j k)
          (extra10.poly witness10.q witness10.word i j k (split Y i j k)) else 0) :=
  batch_bound rows10 batch_blank10 batch_scan10 s f

#print axioms checked10
end T22.Labelled.Seal.Marked
