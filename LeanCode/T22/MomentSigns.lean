import T22.MomentAngleFit
import T22.LocalAngleAccurate
import T22.RankHeight
import T22.RefStrongMinor

namespace T22.Moment.Solid
open T22.Labelled.Seal Rank.Labels
open scoped RealInnerProductSpace
noncomputable section

def multipliers : Vertex → ℕ × ℕ :=
  ![(1984086347776, 234980938911744), (286053277924102144, 1974362214400), (4527839248384, 25422248034304), (897187840000, 445176240640000), (17214665691136, 1934814232576), (3526148169728, 158804084628684800), (2210311995392, 243729286299648), (347601961779200, 2985082232832), (811901915136, 1317710908882944), (1626461507584, 293307000459264), (9615754461184, 1538393702400), (1838042652672, 28229015994368), (17214665691136, 1934814232576), (1984086347776, 234980938911744), (286053277924102144, 1974362214400), (811901915136, 1317710908882944), (5786312122368, 3155715104768), (1262723397845196800, 5668910170112), (9615754461184, 1538393702400), (897187840000, 445176240640000), (4527839248384, 25422248034304), (1626461507584, 293307000459264)]

def signs : Patches :=
  fun i => [⟨false,(multipliers i).1,Theta.table0⟩,⟨true,(multipliers i).2,Theta.table1⟩]

theorem signs_sound : SoundPatches signs :=
  fun k p hp =>
    (List.mem_cons.mp hp).elim
      (fun e => e.symm ▸ common_support Strong.Model.accurate false (multipliers k).1)
      (fun t => (List.mem_cons.mp t).elim
        (fun e => e.symm ▸ common_support Strong.Model.accurate true (multipliers k).2)
        (fun n => (List.not_mem_nil n).elim))

theorem shifted {q : ℕ} {Y : Config} (h : Census.State Y q)
    {i j k : Vertex} (hf : Strong.face q i j k = true) :
    0 ≤ Rank.Sides.det (0.817^2) ⟪Y i,Y j⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫ :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [Strong.face,Bool.and_eq_true] using hf
  let ⟨v,d,hv,hd,hi,hj,hk,_⟩ := h.height i j k ij ik jk
  have hu := h.minimal.1.2
  Rank.Sides.shift_det (hu i) (hu j) (hu k) hv hd hi hj hk

end
end T22.Moment.Solid
