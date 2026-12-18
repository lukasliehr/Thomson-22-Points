import T22.RankMarkedRoute
import T22.RankMarkedRun28

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked28 {Y : Config} (s : Moment.Marked.Setup Y witness28.q witness28.word)
    (f : Forced Y witness28.q witness28.word) :
    ∀ i j k : Label, i < j → j < k →
      witness28.credit i j k ≤ tri (witness28.forms.roots Y) (witness28.forms.shares Y) i j k +
        Q bank28 witness28.word Y i j k +
        (if Strong.face witness28.q i j k then eval (triple witness28.word Y i j k)
          (extra28.poly witness28.q witness28.word i j k (split Y i j k)) else 0) :=
  ref_bound rows28 ref_blank28 ref_scan28 s f

#print axioms checked28
end T22.Labelled.Seal.Marked
