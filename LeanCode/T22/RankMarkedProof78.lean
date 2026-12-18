import T22.RankMarkedCompactBridge
import T22.RankMarkedRun78

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked78 {Y : Config} (s : Moment.Marked.Setup Y witness78.q witness78.word)
    (f : Forced Y witness78.q witness78.word) :
    ∀ i j k : Label, i < j → j < k →
      witness78.credit i j k ≤ tri (witness78.forms.roots Y) (witness78.forms.shares Y) i j k +
        Q bank78 witness78.word Y i j k +
        (if Strong.face witness78.q i j k then eval (triple witness78.word Y i j k)
          (extra78.poly witness78.q witness78.word i j k (split Y i j k)) else 0) :=
  pin_bound rows78 pin_blank78 pin_scan78 s (Piece.exact78 s) f

#print axioms checked78
end T22.Labelled.Seal.Marked
