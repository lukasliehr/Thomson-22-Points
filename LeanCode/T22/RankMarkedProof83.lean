import T22.RankMarkedBatch
import T22.RankMarkedRun83

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked83 {Y : Config} (s : Moment.Marked.Setup Y witness83.q witness83.word)
    (f : Forced Y witness83.q witness83.word) :
    ∀ i j k : Label, i < j → j < k →
      witness83.credit i j k ≤ tri (witness83.forms.roots Y) (witness83.forms.shares Y) i j k +
        Q bank83 witness83.word Y i j k +
        (if Strong.face witness83.q i j k then eval (triple witness83.word Y i j k)
          (extra83.poly witness83.q witness83.word i j k (split Y i j k)) else 0) :=
  batch_bound rows83 batch_blank83 batch_scan83 s f

#print axioms checked83
end T22.Labelled.Seal.Marked
