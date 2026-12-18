import T22.RankMarkedSwift
import T22.RankMarkedRun103

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked103 {Y : Config} (s : Moment.Marked.Setup Y witness103.q witness103.word)
    (f : Forced Y witness103.q witness103.word) :
    ∀ i j k : Label, i < j → j < k →
      witness103.credit i j k ≤ tri (witness103.forms.roots Y) (witness103.forms.shares Y) i j k +
        Q bank103 witness103.word Y i j k +
        (if Strong.face witness103.q i j k then eval (triple witness103.word Y i j k)
          (extra103.poly witness103.q witness103.word i j k (split Y i j k)) else 0) :=
  swift_bound rows103 swift_blank103 swift_scan103 s f

#print axioms checked103
end T22.Labelled.Seal.Marked
