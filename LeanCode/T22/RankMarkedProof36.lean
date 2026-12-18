import T22.RankMarkedSwift
import T22.RankMarkedRun36

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked36 {Y : Config} (s : Moment.Marked.Setup Y witness36.q witness36.word)
    (f : Forced Y witness36.q witness36.word) :
    ∀ i j k : Label, i < j → j < k →
      witness36.credit i j k ≤ tri (witness36.forms.roots Y) (witness36.forms.shares Y) i j k +
        Q bank36 witness36.word Y i j k +
        (if Strong.face witness36.q i j k then eval (triple witness36.word Y i j k)
          (extra36.poly witness36.q witness36.word i j k (split Y i j k)) else 0) :=
  swift_bound rows36 swift_blank36 swift_scan36 s f

#print axioms checked36
end T22.Labelled.Seal.Marked
