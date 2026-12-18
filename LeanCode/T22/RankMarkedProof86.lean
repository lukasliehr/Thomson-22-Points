import T22.RankMarkedBatch
import T22.RankMarkedRun86

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked86 {Y : Config} (s : Moment.Marked.Setup Y witness86.q witness86.word)
    (f : Forced Y witness86.q witness86.word) :
    ∀ i j k : Label, i < j → j < k →
      witness86.credit i j k ≤ tri (witness86.forms.roots Y) (witness86.forms.shares Y) i j k +
        Q bank86 witness86.word Y i j k +
        (if Strong.face witness86.q i j k then eval (triple witness86.word Y i j k)
          (extra86.poly witness86.q witness86.word i j k (split Y i j k)) else 0) :=
  batch_bound rows86 batch_blank86 batch_scan86 s f

#print axioms checked86
end T22.Labelled.Seal.Marked
