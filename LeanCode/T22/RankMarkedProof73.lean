import T22.RankMarkedBatch
import T22.RankMarkedRun73

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked73 {Y : Config} (s : Moment.Marked.Setup Y witness73.q witness73.word)
    (f : Forced Y witness73.q witness73.word) :
    ∀ i j k : Label, i < j → j < k →
      witness73.credit i j k ≤ tri (witness73.forms.roots Y) (witness73.forms.shares Y) i j k +
        Q bank73 witness73.word Y i j k +
        (if Strong.face witness73.q i j k then eval (triple witness73.word Y i j k)
          (extra73.poly witness73.q witness73.word i j k (split Y i j k)) else 0) :=
  batch_bound rows73 batch_blank73 batch_scan73 s f

#print axioms checked73
end T22.Labelled.Seal.Marked
