import T22.RankMarkedBatch
import T22.RankMarkedRun48

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked48 {Y : Config} (s : Moment.Marked.Setup Y witness48.q witness48.word)
    (f : Forced Y witness48.q witness48.word) :
    ∀ i j k : Label, i < j → j < k →
      witness48.credit i j k ≤ tri (witness48.forms.roots Y) (witness48.forms.shares Y) i j k +
        Q bank48 witness48.word Y i j k +
        (if Strong.face witness48.q i j k then eval (triple witness48.word Y i j k)
          (extra48.poly witness48.q witness48.word i j k (split Y i j k)) else 0) :=
  batch_bound rows48 batch_blank48 batch_scan48 s f

#print axioms checked48
end T22.Labelled.Seal.Marked
