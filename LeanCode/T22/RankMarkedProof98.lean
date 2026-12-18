import T22.RankMarkedSwift
import T22.RankMarkedRun98

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked98 {Y : Config} (s : Moment.Marked.Setup Y witness98.q witness98.word)
    (f : Forced Y witness98.q witness98.word) :
    ∀ i j k : Label, i < j → j < k →
      witness98.credit i j k ≤ tri (witness98.forms.roots Y) (witness98.forms.shares Y) i j k +
        Q bank98 witness98.word Y i j k +
        (if Strong.face witness98.q i j k then eval (triple witness98.word Y i j k)
          (extra98.poly witness98.q witness98.word i j k (split Y i j k)) else 0) :=
  swift_bound rows98 swift_blank98 swift_scan98 s f

#print axioms checked98
end T22.Labelled.Seal.Marked
