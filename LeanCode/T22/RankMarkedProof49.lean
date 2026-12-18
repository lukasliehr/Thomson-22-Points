import T22.RankMarkedBridge
import T22.RankMarkedRun49

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked49 {Y : Config} (s : Moment.Marked.Setup Y witness49.q witness49.word)
    (f : Forced Y witness49.q witness49.word) :
    ∀ i j k : Label, i < j → j < k →
      witness49.credit i j k ≤ tri (witness49.forms.roots Y) (witness49.forms.shares Y) i j k +
        Q bank49 witness49.word Y i j k +
        (if Strong.face witness49.q i j k then eval (triple witness49.word Y i j k)
          (extra49.poly witness49.q witness49.word i j k (split Y i j k)) else 0) :=
  bound rows49 blank49 scan49 s f

#print axioms checked49
end T22.Labelled.Seal.Marked
