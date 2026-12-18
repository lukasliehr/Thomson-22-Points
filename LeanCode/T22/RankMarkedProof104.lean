import T22.RankMarkedSwift
import T22.RankMarkedRun104

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked104 {Y : Config} (s : Moment.Marked.Setup Y witness104.q witness104.word)
    (f : Forced Y witness104.q witness104.word) :
    ∀ i j k : Label, i < j → j < k →
      witness104.credit i j k ≤ tri (witness104.forms.roots Y) (witness104.forms.shares Y) i j k +
        Q bank104 witness104.word Y i j k +
        (if Strong.face witness104.q i j k then eval (triple witness104.word Y i j k)
          (extra104.poly witness104.q witness104.word i j k (split Y i j k)) else 0) :=
  swift_bound rows104 swift_blank104 swift_scan104 s f

#print axioms checked104
end T22.Labelled.Seal.Marked
