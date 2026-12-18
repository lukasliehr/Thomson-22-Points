import T22.RankMarkedRoute
import T22.RankMarkedRun29

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked29 {Y : Config} (s : Moment.Marked.Setup Y witness29.q witness29.word)
    (f : Forced Y witness29.q witness29.word) :
    ∀ i j k : Label, i < j → j < k →
      witness29.credit i j k ≤ tri (witness29.forms.roots Y) (witness29.forms.shares Y) i j k +
        Q bank29 witness29.word Y i j k +
        (if Strong.face witness29.q i j k then eval (triple witness29.word Y i j k)
          (extra29.poly witness29.q witness29.word i j k (split Y i j k)) else 0) :=
  ref_bound rows29 ref_blank29 ref_scan29 s f

#print axioms checked29
end T22.Labelled.Seal.Marked
