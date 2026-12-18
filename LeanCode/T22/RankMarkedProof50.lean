import T22.RankMarkedRoute
import T22.RankMarkedRun50

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked50 {Y : Config} (s : Moment.Marked.Setup Y witness50.q witness50.word)
    (f : Forced Y witness50.q witness50.word) :
    ∀ i j k : Label, i < j → j < k →
      witness50.credit i j k ≤ tri (witness50.forms.roots Y) (witness50.forms.shares Y) i j k +
        Q bank50 witness50.word Y i j k +
        (if Strong.face witness50.q i j k then eval (triple witness50.word Y i j k)
          (extra50.poly witness50.q witness50.word i j k (split Y i j k)) else 0) :=
  ref_bound rows50 ref_blank50 ref_scan50 s f

#print axioms checked50
end T22.Labelled.Seal.Marked
