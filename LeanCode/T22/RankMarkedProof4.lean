import T22.RankMarkedBridge
import T22.RankMarkedRun4

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked4 {Y : Config} (s : Moment.Marked.Setup Y witness4.q witness4.word)
    (f : Forced Y witness4.q witness4.word) :
    ∀ i j k : Label, i < j → j < k →
      witness4.credit i j k ≤ tri (witness4.forms.roots Y) (witness4.forms.shares Y) i j k +
        Q bank4 witness4.word Y i j k +
        (if Strong.face witness4.q i j k then eval (triple witness4.word Y i j k)
          (extra4.poly witness4.q witness4.word i j k (split Y i j k)) else 0) :=
  bound rows4 blank4 scan4 s f

#print axioms checked4
end T22.Labelled.Seal.Marked
