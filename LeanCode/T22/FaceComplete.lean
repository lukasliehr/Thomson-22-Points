import T22.FaceSignedProof
import T22.SplitReduce

/-! Full geometric witness for the census. The unperturbed configuration
and its original labels are retained in the orientation proof. -/
noncomputable section
open T22.Drawing T22.DrawingCounts T22.FaceDraw
namespace T22.Split
open Layers

theorem completed_signed {Y : Config} (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (tests : Tests Y) :
    ∃ (q : ℕ) (T : Atlas), Eligible T q ∧ Certified Y T q ∧ Budget Y T ∧
      Signed Y T ∧ Stack 22 (relation T) :=
  have c := tests ha hs hu
  have hd := valid_degrees c.poles hu
  have ⟨s⟩ := perturbed ha c.gaps c.noncrossing
  let a : Layout Y :=
    ⟨nLinks Y,s.nFaces,s.layout hd,s.contact hd,s.fan hd,s.facial hd,
      fun _ => Drawing.Angle.six_by_sort ha c.gaps (s.contact hd) (s.facial hd),
      triangle ha c.gaps (c.cover hu),
      fun deg red =>
        resolve ha c.gaps c.noncrossing s hd
          ((s.contact hd).regular deg (s.fan hd) red (s.facial hd)) (c.cover hu)
          (reduced_connected (s.contact hd) deg (s.fan hd) red)⟩
  have sec : Sectors a.h.atlas := ⟨fun i e => le_trans (by decide : 2 ≤ 3) (a.six i e),c.seven a.h a.fac⟩
  have hr := DrawingCounts.reduce hd _ hu (c.counts a.h hd a.K a.fac) (a.h.edge_common a.fac)
  have reg := a.h.regular hd a.K hr a.fac
  have ⟨T,_,r,st⟩ := a.h.supported_completion hd a.K hr a.fac (a.diagonal hd hr)
  have he := r.eligible reg hd sec hr.maxDefect
  ⟨code T,T,he,r.certify st a.heights ha reg hd sec c.gaps,a.budget r hd hr sec,
    signed (s := s) (d := hd) ha c.gaps c.noncrossing reg (c.cover hu)
      (reduced_connected a.h hd a.K hr) r.path r.sphere r.triangles st,
    connected_reduction he (connected_completion a.h hd a.K hr r.sphere.toRegular r.path)⟩

end T22.Split
