import T22.RankMarkedCompactBridge
import T22.RankMarkedRun27

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked27 {Y : Config} (s : Moment.Marked.Setup Y witness27.q witness27.word)
    (f : Forced Y witness27.q witness27.word) :
    ∀ i j k : Label, i < j → j < k →
      witness27.credit i j k ≤ tri (witness27.forms.roots Y) (witness27.forms.shares Y) i j k +
        Q bank27 witness27.word Y i j k +
        (if Strong.face witness27.q i j k then eval (triple witness27.word Y i j k)
          (extra27.poly witness27.q witness27.word i j k (split Y i j k)) else 0) :=
  compact_bound rows27 compact_blank27 compact_scan27 s f

#print axioms checked27
end T22.Labelled.Seal.Marked
