import T22.RankMarkedSwift
import T22.RankMarkedRun39

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked39 {Y : Config} (s : Moment.Marked.Setup Y witness39.q witness39.word)
    (f : Forced Y witness39.q witness39.word) :
    ∀ i j k : Label, i < j → j < k →
      witness39.credit i j k ≤ tri (witness39.forms.roots Y) (witness39.forms.shares Y) i j k +
        Q bank39 witness39.word Y i j k +
        (if Strong.face witness39.q i j k then eval (triple witness39.word Y i j k)
          (extra39.poly witness39.q witness39.word i j k (split Y i j k)) else 0) :=
  swift_bound rows39 swift_blank39 swift_scan39 s f

#print axioms checked39
end T22.Labelled.Seal.Marked
