import T22.RankMarkedRoute
import T22.RankMarkedRun32

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked32 {Y : Config} (s : Moment.Marked.Setup Y witness32.q witness32.word)
    (f : Forced Y witness32.q witness32.word) :
    ∀ i j k : Label, i < j → j < k →
      witness32.credit i j k ≤ tri (witness32.forms.roots Y) (witness32.forms.shares Y) i j k +
        Q bank32 witness32.word Y i j k +
        (if Strong.face witness32.q i j k then eval (triple witness32.word Y i j k)
          (extra32.poly witness32.q witness32.word i j k (split Y i j k)) else 0) :=
  ref_bound rows32 ref_blank32 ref_scan32 s f

#print axioms checked32
end T22.Labelled.Seal.Marked
