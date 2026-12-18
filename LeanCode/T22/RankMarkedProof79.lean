import T22.RankMarkedCompactBridge
import T22.RankMarkedRun79

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked79 {Y : Config} (s : Moment.Marked.Setup Y witness79.q witness79.word)
    (f : Forced Y witness79.q witness79.word) :
    ∀ i j k : Label, i < j → j < k →
      witness79.credit i j k ≤ tri (witness79.forms.roots Y) (witness79.forms.shares Y) i j k +
        Q bank79 witness79.word Y i j k +
        (if Strong.face witness79.q i j k then eval (triple witness79.word Y i j k)
          (extra79.poly witness79.q witness79.word i j k (split Y i j k)) else 0) :=
  compact_bound rows79 compact_blank79 compact_scan79 s f

#print axioms checked79
end T22.Labelled.Seal.Marked
