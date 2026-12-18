import T22.RankMarkedBridge
import T22.RankMarkedRun41

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked41 {Y : Config} (s : Moment.Marked.Setup Y witness41.q witness41.word)
    (f : Forced Y witness41.q witness41.word) :
    ∀ i j k : Label, i < j → j < k →
      witness41.credit i j k ≤ tri (witness41.forms.roots Y) (witness41.forms.shares Y) i j k +
        Q bank41 witness41.word Y i j k +
        (if Strong.face witness41.q i j k then eval (triple witness41.word Y i j k)
          (extra41.poly witness41.q witness41.word i j k (split Y i j k)) else 0) :=
  bound rows41 blank41 scan41 s f

#print axioms checked41
end T22.Labelled.Seal.Marked
