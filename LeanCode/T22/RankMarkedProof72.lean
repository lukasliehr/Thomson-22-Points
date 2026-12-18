import T22.RankMarkedCompactBridge
import T22.RankMarkedRun72

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked72 {Y : Config} (s : Moment.Marked.Setup Y witness72.q witness72.word)
    (f : Forced Y witness72.q witness72.word) :
    ∀ i j k : Label, i < j → j < k →
      witness72.credit i j k ≤ tri (witness72.forms.roots Y) (witness72.forms.shares Y) i j k +
        Q bank72 witness72.word Y i j k +
        (if Strong.face witness72.q i j k then eval (triple witness72.word Y i j k)
          (extra72.poly witness72.q witness72.word i j k (split Y i j k)) else 0) :=
  compact_bound rows72 compact_blank72 compact_scan72 s f

#print axioms checked72
end T22.Labelled.Seal.Marked
