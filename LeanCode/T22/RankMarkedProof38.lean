import T22.RankMarkedBatch
import T22.RankMarkedRun38

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked38 {Y : Config} (s : Moment.Marked.Setup Y witness38.q witness38.word)
    (f : Forced Y witness38.q witness38.word) :
    ∀ i j k : Label, i < j → j < k →
      witness38.credit i j k ≤ tri (witness38.forms.roots Y) (witness38.forms.shares Y) i j k +
        Q bank38 witness38.word Y i j k +
        (if Strong.face witness38.q i j k then eval (triple witness38.word Y i j k)
          (extra38.poly witness38.q witness38.word i j k (split Y i j k)) else 0) :=
  batch_bound rows38 batch_blank38 batch_scan38 s f

#print axioms checked38
end T22.Labelled.Seal.Marked
