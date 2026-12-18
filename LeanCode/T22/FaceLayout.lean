import T22.FaceResolve
import T22.FaceAzimuth

/-!
# Geometric construction of the completed mesh

The only numerical prerequisites for the contact drawing are C06–C08.
Euler's formula follows from the verified fan. All candidate insertions
are chosen in the original quadrilaterals and carry both support planes.
-/
noncomputable section
namespace T22.Drawing
open T22.DrawingCounts T22.FaceDraw

theorem geometry (Y : Config) : Geometry Y :=
  fun ha gaps degrees nc cover _ _ =>
    have ⟨s⟩ := perturbed ha gaps nc
    ⟨⟨nLinks Y,s.nFaces,s.layout degrees,s.contact degrees,s.fan degrees,s.facial degrees,
      fun _ => Angle.six_by_sort ha gaps (s.contact degrees) (s.facial degrees),
      triangle ha gaps cover,
      fun hd hr =>
        have reg := (s.contact degrees).regular hd (s.fan degrees) hr (s.facial degrees)
        have conn := reduced_connected (s.contact degrees) hd (s.fan degrees) hr
        resolve ha gaps nc s degrees reg cover conn⟩⟩

theorem completed {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (tests : Tests Y) :
    ∃ (q : ℕ) (T : Atlas), Eligible T q ∧ Certified Y T q ∧ Budget Y T :=
  completed_budget ha hs hu tests (geometry Y)

end T22.Drawing
