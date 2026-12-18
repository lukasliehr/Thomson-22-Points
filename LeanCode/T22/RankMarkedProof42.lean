import T22.RankMarkedBatch
import T22.RankMarkedRun42

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked42 {Y : Config} (s : Moment.Marked.Setup Y witness42.q witness42.word)
    (f : Forced Y witness42.q witness42.word) :
    ∀ i j k : Label, i < j → j < k →
      witness42.credit i j k ≤ tri (witness42.forms.roots Y) (witness42.forms.shares Y) i j k +
        Q bank42 witness42.word Y i j k +
        (if Strong.face witness42.q i j k then eval (triple witness42.word Y i j k)
          (extra42.poly witness42.q witness42.word i j k (split Y i j k)) else 0) :=
  batch_bound rows42 batch_blank42 batch_scan42 s f

#print axioms checked42
end T22.Labelled.Seal.Marked
