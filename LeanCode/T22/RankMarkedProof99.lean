import T22.RankMarkedSwift
import T22.RankMarkedRun99

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked99 {Y : Config} (s : Moment.Marked.Setup Y witness99.q witness99.word)
    (f : Forced Y witness99.q witness99.word) :
    ∀ i j k : Label, i < j → j < k →
      witness99.credit i j k ≤ tri (witness99.forms.roots Y) (witness99.forms.shares Y) i j k +
        Q bank99 witness99.word Y i j k +
        (if Strong.face witness99.q i j k then eval (triple witness99.word Y i j k)
          (extra99.poly witness99.q witness99.word i j k (split Y i j k)) else 0) :=
  swift_bound rows99 swift_blank99 swift_scan99 s f

#print axioms checked99
end T22.Labelled.Seal.Marked
