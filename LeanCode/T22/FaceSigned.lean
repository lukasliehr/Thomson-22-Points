import T22.FaceLayout
import T22.FaceGrade

/-! The actual directed triangles on a completed atlas. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.DrawingCounts T22.FaceDraw
namespace T22.Drawing

structure Signed (Y : Config) (T : Atlas) : Prop where
  orient {i j k : Label} : T.Tri i j k → 0 < vol (Y i) (Y j) (Y k)
  sector {i j k m : Label} : T.Tri i j k → T.edge i m →
    0 < vol (Y i) (Y j) (Y m) → 0 < vol (Y i) (Y m) (Y k) → False

end T22.Drawing
