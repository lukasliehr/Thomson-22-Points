import T22.RankMarkedBridge
import T22.RankMarkedRun91

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked91 {Y : Config} (s : Moment.Marked.Setup Y witness91.q witness91.word)
    (f : Forced Y witness91.q witness91.word) :
    ∀ i j k : Label, i < j → j < k →
      witness91.credit i j k ≤ tri (witness91.forms.roots Y) (witness91.forms.shares Y) i j k +
        Q bank91 witness91.word Y i j k +
        (if Strong.face witness91.q i j k then eval (triple witness91.word Y i j k)
          (extra91.poly witness91.q witness91.word i j k (split Y i j k)) else 0) :=
  bound rows91 blank91 scan91 s f

#print axioms checked91
end T22.Labelled.Seal.Marked
