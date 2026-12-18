import T22.RefOrbitClose1
import T22.RefOrbitClose2
import T22.RefOrbitClose3
import T22.RefOrbitClose4

/-! Weakly completed reference graph. A first occupied edge orbit exists
by Price.Stages.first_orbit. All four resulting bounds are unconditional
on the certificate data. -/
namespace T22.Price
open T22.WeakOrbit

theorem orbitBounds : ∀ k : Fin 4, ∀ Y, Moment.Marked.Context Y Census.refCode →
    Stages.First k Y → ceiling < energy Y := by
  intro k
  fin_cases k
  · exact closed1
  · exact closed2
  · exact closed3
  · exact closed4

end T22.Price
