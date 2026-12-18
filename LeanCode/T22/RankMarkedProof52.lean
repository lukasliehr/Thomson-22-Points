import T22.RankMarkedSwift
import T22.RankMarkedRun52

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked52 {Y : Config} (s : Moment.Marked.Setup Y witness52.q witness52.word)
    (f : Forced Y witness52.q witness52.word) :
    ∀ i j k : Label, i < j → j < k →
      witness52.credit i j k ≤ tri (witness52.forms.roots Y) (witness52.forms.shares Y) i j k +
        Q bank52 witness52.word Y i j k +
        (if Strong.face witness52.q i j k then eval (triple witness52.word Y i j k)
          (extra52.poly witness52.q witness52.word i j k (split Y i j k)) else 0) :=
  swift_bound rows52 swift_blank52 swift_scan52 s f

#print axioms checked52
end T22.Labelled.Seal.Marked
