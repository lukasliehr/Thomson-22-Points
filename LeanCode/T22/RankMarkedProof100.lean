import T22.RankMarkedSwift
import T22.RankMarkedRun100

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked100 {Y : Config} (s : Moment.Marked.Setup Y witness100.q witness100.word)
    (f : Forced Y witness100.q witness100.word) :
    ∀ i j k : Label, i < j → j < k →
      witness100.credit i j k ≤ tri (witness100.forms.roots Y) (witness100.forms.shares Y) i j k +
        Q bank100 witness100.word Y i j k +
        (if Strong.face witness100.q i j k then eval (triple witness100.word Y i j k)
          (extra100.poly witness100.q witness100.word i j k (split Y i j k)) else 0) :=
  swift_bound rows100 swift_blank100 swift_scan100 s f

#print axioms checked100
end T22.Labelled.Seal.Marked
