import T22.RankMarkedRoute
import T22.RankMarkedRun30

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked30 {Y : Config} (s : Moment.Marked.Setup Y witness30.q witness30.word)
    (f : Forced Y witness30.q witness30.word) :
    ∀ i j k : Label, i < j → j < k →
      witness30.credit i j k ≤ tri (witness30.forms.roots Y) (witness30.forms.shares Y) i j k +
        Q bank30 witness30.word Y i j k +
        (if Strong.face witness30.q i j k then eval (triple witness30.word Y i j k)
          (extra30.poly witness30.q witness30.word i j k (split Y i j k)) else 0) :=
  ref_bound rows30 ref_blank30 ref_scan30 s f

#print axioms checked30
end T22.Labelled.Seal.Marked
