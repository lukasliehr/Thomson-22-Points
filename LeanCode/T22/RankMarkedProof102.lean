import T22.RankMarkedCompactBridge
import T22.RankMarkedRun102

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked102 {Y : Config} (s : Moment.Marked.Setup Y witness102.q witness102.word)
    (f : Forced Y witness102.q witness102.word) :
    ∀ i j k : Label, i < j → j < k →
      witness102.credit i j k ≤ tri (witness102.forms.roots Y) (witness102.forms.shares Y) i j k +
        Q bank102 witness102.word Y i j k +
        (if Strong.face witness102.q i j k then eval (triple witness102.word Y i j k)
          (extra102.poly witness102.q witness102.word i j k (split Y i j k)) else 0) :=
  compact_bound rows102 compact_blank102 compact_scan102 s f

#print axioms checked102
end T22.Labelled.Seal.Marked
