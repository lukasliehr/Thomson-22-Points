import T22.RefStrongSound
import T22.RefStrongPairs47
import T22.RefStrongCovered47

noncomputable section
namespace T22.Labelled.Seal
set_option maxRecDepth 32000
set_option maxHeartbeats 10000000

theorem costs47 : ∀ i, ordinary47.costs i = true := by decide +kernel
theorem symmetric47 : ordinary47.Symmetric := by decide +kernel

theorem verified47 : Case.Verified ordinary47 route47 :=
  ⟨ordinary47_rows,ordinary47_total,costs47,symmetric47,by decide,by decide,
    ordinary47_pairs,links47_all,covered47⟩

end T22.Labelled.Seal

namespace T22.Census
open Labelled.Seal

theorem sieve47 : ∀ Y, State Y (sieve.row 47) → Price.Compatible Y (sieve.row 47) →
    Full Y (sieve.row 47) → Packed.Bern.Nonedges Y (sieve.row 47) → ceiling < energy Y :=
  by rw [← ordinary47_graph]
     exact fun _ => Case.exclude verified47

end T22.Census
