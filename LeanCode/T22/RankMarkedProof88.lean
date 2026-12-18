import T22.RankMarkedBatch
import T22.RankMarkedRun88

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked88 {Y : Config} (s : Moment.Marked.Setup Y witness88.q witness88.word)
    (f : Forced Y witness88.q witness88.word) :
    ∀ i j k : Label, i < j → j < k →
      witness88.credit i j k ≤ tri (witness88.forms.roots Y) (witness88.forms.shares Y) i j k +
        Q bank88 witness88.word Y i j k +
        (if Strong.face witness88.q i j k then eval (triple witness88.word Y i j k)
          (extra88.poly witness88.q witness88.word i j k (split Y i j k)) else 0) :=
  batch_bound rows88 batch_blank88 batch_scan88 s f

#print axioms checked88
end T22.Labelled.Seal.Marked
