import T22.RankMarkedBatch
import T22.RankMarkedRun17

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked17 {Y : Config} (s : Moment.Marked.Setup Y witness17.q witness17.word)
    (f : Forced Y witness17.q witness17.word) :
    ∀ i j k : Label, i < j → j < k →
      witness17.credit i j k ≤ tri (witness17.forms.roots Y) (witness17.forms.shares Y) i j k +
        Q bank17 witness17.word Y i j k +
        (if Strong.face witness17.q i j k then eval (triple witness17.word Y i j k)
          (extra17.poly witness17.q witness17.word i j k (split Y i j k)) else 0) :=
  batch_bound rows17 batch_blank17 batch_scan17 s f

#print axioms checked17
end T22.Labelled.Seal.Marked
