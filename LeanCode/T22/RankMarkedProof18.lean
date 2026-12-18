import T22.RankMarkedBatch
import T22.RankMarkedRun18

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked18 {Y : Config} (s : Moment.Marked.Setup Y witness18.q witness18.word)
    (f : Forced Y witness18.q witness18.word) :
    ∀ i j k : Label, i < j → j < k →
      witness18.credit i j k ≤ tri (witness18.forms.roots Y) (witness18.forms.shares Y) i j k +
        Q bank18 witness18.word Y i j k +
        (if Strong.face witness18.q i j k then eval (triple witness18.word Y i j k)
          (extra18.poly witness18.q witness18.word i j k (split Y i j k)) else 0) :=
  batch_bound rows18 batch_blank18 batch_scan18 s f

#print axioms checked18
end T22.Labelled.Seal.Marked
