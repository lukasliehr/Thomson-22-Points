import T22.RankMarkedBatch
import T22.RankMarkedRun44

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked44 {Y : Config} (s : Moment.Marked.Setup Y witness44.q witness44.word)
    (f : Forced Y witness44.q witness44.word) :
    ∀ i j k : Label, i < j → j < k →
      witness44.credit i j k ≤ tri (witness44.forms.roots Y) (witness44.forms.shares Y) i j k +
        Q bank44 witness44.word Y i j k +
        (if Strong.face witness44.q i j k then eval (triple witness44.word Y i j k)
          (extra44.poly witness44.q witness44.word i j k (split Y i j k)) else 0) :=
  batch_bound rows44 batch_blank44 batch_scan44 s f

#print axioms checked44
end T22.Labelled.Seal.Marked
