import T22.RankMarkedSwift
import T22.RankMarkedRun31

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked31 {Y : Config} (s : Moment.Marked.Setup Y witness31.q witness31.word)
    (f : Forced Y witness31.q witness31.word) :
    ∀ i j k : Label, i < j → j < k →
      witness31.credit i j k ≤ tri (witness31.forms.roots Y) (witness31.forms.shares Y) i j k +
        Q bank31 witness31.word Y i j k +
        (if Strong.face witness31.q i j k then eval (triple witness31.word Y i j k)
          (extra31.poly witness31.q witness31.word i j k (split Y i j k)) else 0) :=
  swift_bound rows31 swift_blank31 swift_scan31 s f

#print axioms checked31
end T22.Labelled.Seal.Marked
