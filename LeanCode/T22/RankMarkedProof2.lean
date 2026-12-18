import T22.RankMarkedBatch
import T22.RankMarkedRun2

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked2 {Y : Config} (s : Moment.Marked.Setup Y witness2.q witness2.word)
    (f : Forced Y witness2.q witness2.word) :
    ∀ i j k : Label, i < j → j < k →
      witness2.credit i j k ≤ tri (witness2.forms.roots Y) (witness2.forms.shares Y) i j k +
        Q bank2 witness2.word Y i j k +
        (if Strong.face witness2.q i j k then eval (triple witness2.word Y i j k)
          (extra2.poly witness2.q witness2.word i j k (split Y i j k)) else 0) :=
  batch_bound rows2 batch_blank2 batch_scan2 s f

#print axioms checked2
end T22.Labelled.Seal.Marked
