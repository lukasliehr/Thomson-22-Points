import T22.RankMarkedCompactBridge
import T22.RankMarkedRun33

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked33 {Y : Config} (s : Moment.Marked.Setup Y witness33.q witness33.word)
    (f : Forced Y witness33.q witness33.word) :
    ∀ i j k : Label, i < j → j < k →
      witness33.credit i j k ≤ tri (witness33.forms.roots Y) (witness33.forms.shares Y) i j k +
        Q bank33 witness33.word Y i j k +
        (if Strong.face witness33.q i j k then eval (triple witness33.word Y i j k)
          (extra33.poly witness33.q witness33.word i j k (split Y i j k)) else 0) :=
  compact_bound rows33 compact_blank33 compact_scan33 s f

#print axioms checked33
end T22.Labelled.Seal.Marked
