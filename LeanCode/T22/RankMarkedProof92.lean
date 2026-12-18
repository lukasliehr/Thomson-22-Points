import T22.RankMarkedBatch
import T22.RankMarkedRun92

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked92 {Y : Config} (s : Moment.Marked.Setup Y witness92.q witness92.word)
    (f : Forced Y witness92.q witness92.word) :
    ∀ i j k : Label, i < j → j < k →
      witness92.credit i j k ≤ tri (witness92.forms.roots Y) (witness92.forms.shares Y) i j k +
        Q bank92 witness92.word Y i j k +
        (if Strong.face witness92.q i j k then eval (triple witness92.word Y i j k)
          (extra92.poly witness92.q witness92.word i j k (split Y i j k)) else 0) :=
  batch_bound rows92 batch_blank92 batch_scan92 s f

#print axioms checked92
end T22.Labelled.Seal.Marked
