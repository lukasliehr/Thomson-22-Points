import T22.RankMarkedCompactBridge
import T22.RankMarkedRun34

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked34 {Y : Config} (s : Moment.Marked.Setup Y witness34.q witness34.word)
    (f : Forced Y witness34.q witness34.word) :
    ∀ i j k : Label, i < j → j < k →
      witness34.credit i j k ≤ tri (witness34.forms.roots Y) (witness34.forms.shares Y) i j k +
        Q bank34 witness34.word Y i j k +
        (if Strong.face witness34.q i j k then eval (triple witness34.word Y i j k)
          (extra34.poly witness34.q witness34.word i j k (split Y i j k)) else 0) :=
  compact_bound rows34 compact_blank34 compact_scan34 s f

#print axioms checked34
end T22.Labelled.Seal.Marked
