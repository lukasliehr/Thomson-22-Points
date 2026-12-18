import T22.PregraphPhase
import T22.PregraphFixed
import Mathlib.Analysis.Real.Pi.Bounds

/-! The total sector charge and both exact incidence counts give
an affine upper bound on the mesh degree defect. -/
noncomputable section
namespace T22.Pregraph
open Real Finset Rank.TripleSum
set_option maxHeartbeats 1700000

def ends (Y : Frame) :=
  Y.T.fours + (univ.filter (fun i => Y.T.degree i = 7)).card

theorem wedge_count (Y : Frame) : wedges Y = 270 + ends Y :=
  have h : wedges Y + 330 = 5*sumDeg Y + ends Y :=
    by
      simpa [wedges,sumDeg,ends,Drawing.Atlas.fours,degree_eq,sum_add_distrib,← mul_sum,
       add_assoc] using sum_congr (s₁ := univ) rfl (fun i _ => DrawingCounts.pointwise (Y.bounds.lower i) (Y.bounds.upper i))
  by rw [Y.twice] at h; omega

theorem totals (Y : Frame) : Multiplicity Y 60 40 (wedges Y) :=
  ⟨by simpa only [Nat.cast_ofNat] using edge_total Y 60 Y.twice,
    wedge_total Y.bounds,triangle_total Y⟩

namespace Data
variable (D : Data) (Y : Frame)

theorem bonus_eq :
    D.bonus Y = (fun i j k => lift3 Y D.affine i j k + lift3 Y D.fee i j k -
        shares (D.charge Y) i j k + shares (D.pay Y) i j k) :=
  funext fun i => funext fun j => funext fun k => by
    simp only [Data.bonus,Data.credit,lift3,Data.fee,Rank.TripleSum.shares,Data.charge,Data.pay,
      tag_swap Y k j,tag_swap Y j i,tag_swap Y k i]

def valid (D : Data) : Prop :=
  0 ≤ D.sector ∧ D.row.C ≤ 0 ∧
  ((D.row.A + 2*D.row.B + 10*D.row.C)*60 + D.row.C*4 + D.sector*44*3141592654)*2^49 < D.row.L

instance (D : Data) : Decidable D.valid := by unfold valid; infer_instance

theorem wins : fixed.valid := by decide +kernel
#print axioms wins
theorem finish_mesh (hp : D.Prepared) (hc : D.Checked) (hz : D.valid) (hmax : D.maxval = 7) :
    ends Y ≤ 3 :=
  have hs := stationary_of_minimizes Y.state.minimal
  have h := Inputs.aggregate (D:=D) (Y:=Y) ⟨hp,Y.state.minimal.1,Y.state.cap⟩ hs hc
  have hm := D.tax_nonneg Y Y.bounds (fun i => (Y.bounds.upper i).trans_eq hmax.symm)
  have ha := D.pay_total Y
  have hu : energy Y ≤ 185.28753615 := Y.state.bound
  have ⟨hsig,hlow,hwin⟩ := hz
  have ht : (D.sector:ℝ) * π ≤ D.sector * 3.141592654 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_d20]) (by exact_mod_cast hsig)
  have hwin' :
      ((D.row.A + 2*(D.row.B:ℝ) + 10*D.row.C)*60 + D.row.C*4 +
        (D.sector:ℝ)*44*3141592654)*2^49 < (D.row.L:ℝ) := by exact_mod_cast hwin
  le_of_not_gt fun bad =>
    have hf : (4:ℝ) ≤ ends Y := by exact_mod_cast (show 4 ≤ ends Y from bad)
    have he := mul_le_mul_of_nonpos_left hf (show (D.row.C:ℝ) ≤ 0 by exact_mod_cast hlow)
    by
    rw [D.bonus_eq,triples_add,triple_sub,triples_add,D.affine_total (totals Y),D.fee_total (totals Y), wedge_count] at h
    simp only [scale,c,a,b,g,d,l₀,l₁,l₂,l₃,DrawingCounts.Row.A,DrawingCounts.Row.B,DrawingCounts.Row.C,
      DrawingCounts.Row.L,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_add,
      Nat.cast_add,Nat.cast_ofNat] at h ha hwin' he
    linarith only [hu,hm,ha,ht,h,hwin',he]

#print axioms finish_mesh
end Data
end T22.Pregraph
