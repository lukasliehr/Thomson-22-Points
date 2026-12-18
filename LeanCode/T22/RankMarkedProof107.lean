import T22.RankMarkedBatch
import T22.RankMarkedRun107

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked107 {Y : Config} (s : Moment.Marked.Setup Y witness107.q witness107.word)
    (f : Forced Y witness107.q witness107.word) :
    ∀ i j k : Label, i < j → j < k →
      witness107.credit i j k ≤ tri (witness107.forms.roots Y) (witness107.forms.shares Y) i j k +
        Q bank107 witness107.word Y i j k +
        (if Strong.face witness107.q i j k then eval (triple witness107.word Y i j k)
          (extra107.poly witness107.q witness107.word i j k (split Y i j k)) else 0) :=
  batch_bound rows107 batch_blank107 batch_scan107 s f

#print axioms checked107
end T22.Labelled.Seal.Marked
