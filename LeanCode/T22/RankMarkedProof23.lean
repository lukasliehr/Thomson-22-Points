import T22.RankMarkedBatch
import T22.RankMarkedRun23

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked23 {Y : Config} (s : Moment.Marked.Setup Y witness23.q witness23.word)
    (f : Forced Y witness23.q witness23.word) :
    ∀ i j k : Label, i < j → j < k →
      witness23.credit i j k ≤ tri (witness23.forms.roots Y) (witness23.forms.shares Y) i j k +
        Q bank23 witness23.word Y i j k +
        (if Strong.face witness23.q i j k then eval (triple witness23.word Y i j k)
          (extra23.poly witness23.q witness23.word i j k (split Y i j k)) else 0) :=
  batch_bound rows23 batch_blank23 batch_scan23 s f

#print axioms checked23
end T22.Labelled.Seal.Marked
