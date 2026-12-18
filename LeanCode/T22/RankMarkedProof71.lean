import T22.RankMarkedBatch
import T22.RankMarkedRun71

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked71 {Y : Config} (s : Moment.Marked.Setup Y witness71.q witness71.word)
    (f : Forced Y witness71.q witness71.word) :
    ∀ i j k : Label, i < j → j < k →
      witness71.credit i j k ≤ tri (witness71.forms.roots Y) (witness71.forms.shares Y) i j k +
        Q bank71 witness71.word Y i j k +
        (if Strong.face witness71.q i j k then eval (triple witness71.word Y i j k)
          (extra71.poly witness71.q witness71.word i j k (split Y i j k)) else 0) :=
  batch_bound rows71 batch_blank71 batch_scan71 s f

#print axioms checked71
end T22.Labelled.Seal.Marked
