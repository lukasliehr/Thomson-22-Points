import T22.RankMarkedBridge
import T22.RankMarkedRun26

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked26 {Y : Config} (s : Moment.Marked.Setup Y witness26.q witness26.word)
    (f : Forced Y witness26.q witness26.word) :
    ∀ i j k : Label, i < j → j < k →
      witness26.credit i j k ≤ tri (witness26.forms.roots Y) (witness26.forms.shares Y) i j k +
        Q bank26 witness26.word Y i j k +
        (if Strong.face witness26.q i j k then eval (triple witness26.word Y i j k)
          (extra26.poly witness26.q witness26.word i j k (split Y i j k)) else 0) :=
  bound rows26 blank26 scan26 s f

#print axioms checked26
end T22.Labelled.Seal.Marked
