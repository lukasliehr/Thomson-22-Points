import T22.RankMarkedBatch
import T22.RankMarkedRun11

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked11 {Y : Config} (s : Moment.Marked.Setup Y witness11.q witness11.word)
    (f : Forced Y witness11.q witness11.word) :
    ∀ i j k : Label, i < j → j < k →
      witness11.credit i j k ≤ tri (witness11.forms.roots Y) (witness11.forms.shares Y) i j k +
        Q bank11 witness11.word Y i j k +
        (if Strong.face witness11.q i j k then eval (triple witness11.word Y i j k)
          (extra11.poly witness11.q witness11.word i j k (split Y i j k)) else 0) :=
  batch_bound rows11 batch_blank11 batch_scan11 s f

#print axioms checked11
end T22.Labelled.Seal.Marked
