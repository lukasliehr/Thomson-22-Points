import T22.RankMarkedSwift
import T22.RankMarkedRun101

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked101 {Y : Config} (s : Moment.Marked.Setup Y witness101.q witness101.word)
    (f : Forced Y witness101.q witness101.word) :
    ∀ i j k : Label, i < j → j < k →
      witness101.credit i j k ≤ tri (witness101.forms.roots Y) (witness101.forms.shares Y) i j k +
        Q bank101 witness101.word Y i j k +
        (if Strong.face witness101.q i j k then eval (triple witness101.word Y i j k)
          (extra101.poly witness101.q witness101.word i j k (split Y i j k)) else 0) :=
  swift_bound rows101 swift_blank101 swift_scan101 s f

#print axioms checked101
end T22.Labelled.Seal.Marked
