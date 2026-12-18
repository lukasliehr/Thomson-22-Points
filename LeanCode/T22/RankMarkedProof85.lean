import T22.RankMarkedBatch
import T22.RankMarkedRun85

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked85 {Y : Config} (s : Moment.Marked.Setup Y witness85.q witness85.word)
    (f : Forced Y witness85.q witness85.word) :
    ∀ i j k : Label, i < j → j < k →
      witness85.credit i j k ≤ tri (witness85.forms.roots Y) (witness85.forms.shares Y) i j k +
        Q bank85 witness85.word Y i j k +
        (if Strong.face witness85.q i j k then eval (triple witness85.word Y i j k)
          (extra85.poly witness85.q witness85.word i j k (split Y i j k)) else 0) :=
  batch_bound rows85 batch_blank85 batch_scan85 s f

#print axioms checked85
end T22.Labelled.Seal.Marked
