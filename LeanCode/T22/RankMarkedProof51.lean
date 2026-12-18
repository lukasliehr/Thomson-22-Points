import T22.RankMarkedBatch
import T22.RankMarkedRun51

namespace T22.Labelled.Seal.Marked
open CAP.ThreePoint Unordered Moment.MarkCharge MvPolynomial

theorem checked51 {Y : Config} (s : Moment.Marked.Setup Y witness51.q witness51.word)
    (f : Forced Y witness51.q witness51.word) :
    ∀ i j k : Label, i < j → j < k →
      witness51.credit i j k ≤ tri (witness51.forms.roots Y) (witness51.forms.shares Y) i j k +
        Q bank51 witness51.word Y i j k +
        (if Strong.face witness51.q i j k then eval (triple witness51.word Y i j k)
          (extra51.poly witness51.q witness51.word i j k (split Y i j k)) else 0) :=
  batch_bound rows51 batch_blank51 batch_scan51 s f

#print axioms checked51
end T22.Labelled.Seal.Marked
