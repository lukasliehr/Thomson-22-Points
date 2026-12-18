import T22.RankMarkedSwift
import T22.RankMarkedRun37

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked37 {Y : Config} (s : Moment.Marked.Setup Y witness37.q witness37.word)
    (f : Forced Y witness37.q witness37.word) :
    ∀ i j k : Label, i < j → j < k →
      witness37.credit i j k ≤ tri (witness37.forms.roots Y) (witness37.forms.shares Y) i j k +
        Q bank37 witness37.word Y i j k +
        (if Strong.face witness37.q i j k then eval (triple witness37.word Y i j k)
          (extra37.poly witness37.q witness37.word i j k (split Y i j k)) else 0) :=
  swift_bound rows37 swift_blank37 swift_scan37 s f

#print axioms checked37
end T22.Labelled.Seal.Marked
