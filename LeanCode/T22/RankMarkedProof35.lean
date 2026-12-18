import T22.RankMarkedRoute
import T22.RankMarkedRun35

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked35 {Y : Config} (s : Moment.Marked.Setup Y witness35.q witness35.word)
    (f : Forced Y witness35.q witness35.word) :
    ∀ i j k : Label, i < j → j < k →
      witness35.credit i j k ≤ tri (witness35.forms.roots Y) (witness35.forms.shares Y) i j k +
        Q bank35 witness35.word Y i j k +
        (if Strong.face witness35.q i j k then eval (triple witness35.word Y i j k)
          (extra35.poly witness35.q witness35.word i j k (split Y i j k)) else 0) :=
  ref_bound rows35 ref_blank35 ref_scan35 s f

#print axioms checked35
end T22.Labelled.Seal.Marked
