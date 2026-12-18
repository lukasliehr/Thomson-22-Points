import T22.RankMarkedBridge
import T22.RankMarkedRun0

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked0 {Y : Config} (s : Moment.Marked.Setup Y witness0.q witness0.word)
    (f : Forced Y witness0.q witness0.word) :
    ∀ i j k : Label, i < j → j < k →
      witness0.credit i j k ≤ tri (witness0.forms.roots Y) (witness0.forms.shares Y) i j k +
        Q bank0 witness0.word Y i j k +
        (if Strong.face witness0.q i j k then eval (triple witness0.word Y i j k)
          (extra0.poly witness0.q witness0.word i j k (split Y i j k)) else 0) :=
  bound rows0 blank0 scan0 s f

#print axioms checked0
end T22.Labelled.Seal.Marked
