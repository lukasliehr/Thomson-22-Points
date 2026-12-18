import T22.RankMarkedBatch
import T22.RankMarkedRun90

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked90 {Y : Config} (s : Moment.Marked.Setup Y witness90.q witness90.word)
    (f : Forced Y witness90.q witness90.word) :
    ∀ i j k : Label, i < j → j < k →
      witness90.credit i j k ≤ tri (witness90.forms.roots Y) (witness90.forms.shares Y) i j k +
        Q bank90 witness90.word Y i j k +
        (if Strong.face witness90.q i j k then eval (triple witness90.word Y i j k)
          (extra90.poly witness90.q witness90.word i j k (split Y i j k)) else 0) :=
  batch_bound rows90 batch_blank90 batch_scan90 s f

#print axioms checked90
end T22.Labelled.Seal.Marked
