import T22.RefStrongSound
import T22.RefStrongPairs28
import T22.RefStrongCovered28

noncomputable section
namespace T22.Labelled.Seal
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

theorem costs28 : ∀ i, ordinary28.costs i = true := by decide +kernel
theorem symmetric28 : ordinary28.Symmetric := by decide +kernel

theorem verified28 : Case.Verified ordinary28 route28 :=
  ⟨ordinary28_rows,ordinary28_total,costs28,symmetric28,by decide,by decide,
    ordinary28_pairs,links28_all,covered28⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem strong28 : ∀ Y, State Y (strong.row 28) → Price.Compatible Y (strong.row 28) →
    Full Y (strong.row 28) → Packed.Bern.Nonedges Y (strong.row 28) → ceiling < energy Y :=
  by rw [← ordinary28_graph]
     exact fun _ => Case.exclude verified28

end T22.Census
