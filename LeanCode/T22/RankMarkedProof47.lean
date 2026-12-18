import T22.RankMarkedBatch
import T22.RankMarkedRun47

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked47 {Y : Config} (s : Moment.Marked.Setup Y witness47.q witness47.word)
    (f : Forced Y witness47.q witness47.word) :
    ∀ i j k : Label, i < j → j < k →
      witness47.credit i j k ≤ tri (witness47.forms.roots Y) (witness47.forms.shares Y) i j k +
        Q bank47 witness47.word Y i j k +
        (if Strong.face witness47.q i j k then eval (triple witness47.word Y i j k)
          (extra47.poly witness47.q witness47.word i j k (split Y i j k)) else 0) :=
  batch_bound rows47 batch_blank47 batch_scan47 s f

#print axioms checked47
end T22.Labelled.Seal.Marked
