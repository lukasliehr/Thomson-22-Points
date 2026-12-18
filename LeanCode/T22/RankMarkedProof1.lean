import T22.RankMarkedBridge
import T22.RankMarkedRun1

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked1 {Y : Config} (s : Moment.Marked.Setup Y witness1.q witness1.word)
    (f : Forced Y witness1.q witness1.word) :
    ∀ i j k : Label, i < j → j < k →
      witness1.credit i j k ≤ tri (witness1.forms.roots Y) (witness1.forms.shares Y) i j k +
        Q bank1 witness1.word Y i j k +
        (if Strong.face witness1.q i j k then eval (triple witness1.word Y i j k)
          (extra1.poly witness1.q witness1.word i j k (split Y i j k)) else 0) :=
  bound rows1 blank1 scan1 s f

#print axioms checked1
end T22.Labelled.Seal.Marked
