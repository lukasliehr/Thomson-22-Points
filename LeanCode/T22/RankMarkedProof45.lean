import T22.RankMarkedBatch
import T22.RankMarkedRun45

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked45 {Y : Config} (s : Moment.Marked.Setup Y witness45.q witness45.word)
    (f : Forced Y witness45.q witness45.word) :
    ∀ i j k : Label, i < j → j < k →
      witness45.credit i j k ≤ tri (witness45.forms.roots Y) (witness45.forms.shares Y) i j k +
        Q bank45 witness45.word Y i j k +
        (if Strong.face witness45.q i j k then eval (triple witness45.word Y i j k)
          (extra45.poly witness45.q witness45.word i j k (split Y i j k)) else 0) :=
  batch_bound rows45 batch_blank45 batch_scan45 s f

#print axioms checked45
end T22.Labelled.Seal.Marked
