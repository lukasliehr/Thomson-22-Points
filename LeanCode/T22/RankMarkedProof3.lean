import T22.RankMarkedBridge
import T22.RankMarkedRun3

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked3 {Y : Config} (s : Moment.Marked.Setup Y witness3.q witness3.word)
    (f : Forced Y witness3.q witness3.word) :
    ∀ i j k : Label, i < j → j < k →
      witness3.credit i j k ≤ tri (witness3.forms.roots Y) (witness3.forms.shares Y) i j k +
        Q bank3 witness3.word Y i j k +
        (if Strong.face witness3.q i j k then eval (triple witness3.word Y i j k)
          (extra3.poly witness3.q witness3.word i j k (split Y i j k)) else 0) :=
  bound rows3 blank3 scan3 s f

#print axioms checked3
end T22.Labelled.Seal.Marked
