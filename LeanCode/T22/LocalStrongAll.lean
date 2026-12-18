import T22.LocalStrongRoute
import T22.LocalStrongJoined

/-! C14. The full 21,575-record zonal forest, with exact retention of
the 63 records of the final sieve. Every branch preserves the graph code. -/
namespace T22.Strong.Ordinary
open Census

theorem forest {Y : Config} {q : ℕ} (hs : State Y q) (hp : Price.Compatible Y q)
    (hf : Full Y q) (hn : Packed.Bern.Nonedges Y q) :
    fullLeft.has q → Census.sieve.has q :=
  Run.retain Run.allRows hs hp hf hn

end T22.Strong.Ordinary
