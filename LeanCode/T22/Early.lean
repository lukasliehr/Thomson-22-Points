import T22.TwoClosed
import T22.ForceCounts
import T22.ForceValPoles
import T22.ForceValSectors
import T22.ForceCross
import T22.ForceHole
import T22.FaceLayout
import T22.Candidate

/-! The geometric completion uses the strict cap, both incidence
inequalities, the sector bounds and the contact counts. -/
noncomputable section
namespace T22.Census

theorem contact_tests (Y : Config) : Drawing.Tests Y :=
  fun ha hs hu =>
    ⟨Force.gaps ha hs hu (Two.closed ha hs hu),
      Force.crossing ha hs hu,
      Force.poles ha hs hu, Force.six_sectors ha hs hu,
      fun h hd K fac => Force.counts ha hs hu h hd K fac, Force.hole ha hs hu⟩

#print axioms contact_tests
end T22.Census
