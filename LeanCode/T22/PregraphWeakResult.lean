import T22.PregraphWeakForce

/-! A sufficient integer budget for at most five weak edges.
Both signs of the degree coefficient are permitted. -/
noncomputable section
namespace T22.Pregraph.Data
open Real Finset Rank.TripleSum
set_option maxHeartbeats 1800000

def canCap (D : Data) (r : ℕ) : Prop :=
  0 ≤ D.sector ∧
  ((D.row.A + 2*D.row.B + 10*D.row.C)*60 + max (D.row.C*3) 0 + D.sector*44*3141592654 -
    (r:ℤ)*12*10^9)*2^49 < D.row.L

instance (D : Data) (r : ℕ) : Decidable (D.canCap r) := by unfold canCap; infer_instance

theorem count_cap (D : Data) (Y : Frame) {r : ℕ}
    (hp : D.Prepared) (hc : D.Checked) (hr : D.Levy r) (hz : D.canCap r)
    (hmax : D.maxval = 7) (hed : ends Y ≤ 3) : losses Y ≤ 10 :=
  have hs := stationary_of_minimizes Y.state.minimal
  have h := Inputs.stronger (D:=D) (Y:=Y) ⟨hp,Y.state.minimal.1,Y.state.cap⟩ hs hc hr
  have hm := D.tax_nonneg Y Y.bounds (fun i => (Y.bounds.upper i).trans_eq hmax.symm)
  have ha := D.pay_total Y
  have hu : energy Y ≤ 185.28753615 := Y.state.bound
  have ⟨hsig,hwin⟩ := hz
  have ht : (D.sector:ℝ) * π ≤ D.sector * 3.141592654 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.pi_lt_d20]) (by exact_mod_cast hsig)
  have hwin' :
      ((D.row.A + 2*(D.row.B:ℝ) + 10*D.row.C)*60 + ((max (D.row.C*3) 0:ℤ):ℝ) +
        (D.sector:ℝ)*44*3141592654 - (r:ℝ)*12*10^9)*2^49 < (D.row.L:ℝ) := by exact_mod_cast hwin
  have he : (D.row.C:ℝ) * (ends Y:ℝ) ≤ ((max (D.row.C*3) 0:ℤ):ℝ) :=
    have small : (ends Y:ℤ) ≤ 3 := by exact_mod_cast hed
    have z : D.row.C * (ends Y:ℤ) ≤ max (D.row.C*3) 0 :=
      (le_total D.row.C 0).elim
        (fun t => (mul_nonpos_of_nonpos_of_nonneg t (Int.natCast_nonneg _)).trans (le_max_right _ _))
        (fun t => (mul_le_mul_of_nonneg_left small t).trans (le_max_left _ _))
    by exact_mod_cast z
  le_of_not_gt fun bad =>
    have loss : 12 ≤ losses Y := by have := even_losses Y; omega
    have paid := mul_le_mul_of_nonneg_right (show (12:ℝ) ≤ losses Y by exact_mod_cast loss)
      (Nat.cast_nonneg (α:=ℝ) r)
    by
      rw [D.bonus_eq,triples_add,triple_sub,triples_add,D.affine_total (totals Y),D.fee_total (totals Y), wedge_count] at h
      simp only [scale,c,a,b,g,d,l₀,l₁,l₂,l₃,DrawingCounts.Row.A,DrawingCounts.Row.B,DrawingCounts.Row.C,
        DrawingCounts.Row.L,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sub,Int.cast_add,
        Int.cast_natCast,Nat.cast_add,Nat.cast_ofNat] at h ha hwin' he
      linarith only [h,hm,ha,hu,ht,hwin',he,paid]


#print axioms count_cap
end T22.Pregraph.Data
