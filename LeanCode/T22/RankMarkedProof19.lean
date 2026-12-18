import T22.RankMarkedBatch
import T22.RankMarkedRun19

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked19 {Y : Config} (s : Moment.Marked.Setup Y witness19.q witness19.word)
    (f : Forced Y witness19.q witness19.word) :
    ∀ i j k : Label, i < j → j < k →
      witness19.credit i j k ≤ tri (witness19.forms.roots Y) (witness19.forms.shares Y) i j k +
        Q bank19 witness19.word Y i j k +
        (if Strong.face witness19.q i j k then eval (triple witness19.word Y i j k)
          (extra19.poly witness19.q witness19.word i j k (split Y i j k)) else 0) :=
  batch_bound rows19 batch_blank19 batch_scan19 s f

#print axioms checked19
end T22.Labelled.Seal.Marked
