import T22.ForceExpr0
import T22.ForceExactAxes
import T22.ForceRowCap0
import T22.ForceRowCap1

open T22.Force.Poly T22.Force.Exact
noncomputable section
namespace T22.Force.Sign0
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option Elab.async false

section
open RowCap0

theorem constant0_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    constant0.value u v z = (scale:ℝ) *
      ((1+witness.c*(1+z))*taylor (83/100) (42874646285627/25000000000000) z + witness.base z - 185.28753615) := by
  rw [base_eq z hl hu]
  simp only [constant0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow, t_eq,
    scale, Nat.cast_ofNat, taylor, cubic, charge, show witness.c = (2460976411153/10000000000000) by rfl]
  ring

theorem varying0_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    varying0.value u v z = (scale:ℝ) * 20 * witness.lin z (pairT u) (pairT v) := by
  rw [linear_eq z (pairT u) (pairT v) hl hu]
  simp only [varying0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, scale, Nat.cast_ofNat,
    modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode7m0, mode7m2, mode7m4, mode7m6, mode8m0, mode8m2, mode8m4, mode8m6, mode8m8,
    eRad1m0_eq, eRad2m0_eq, eRad2m2_eq, eRad3m0_eq, eRad3m2_eq, eRad4m0_eq, eRad4m2_eq, eRad4m4_eq, eRad5m0_eq, eRad5m2_eq, eRad5m4_eq, eRad6m0_eq, eRad6m2_eq, eRad6m4_eq, eRad6m6_eq, eRad7m0_eq, eRad7m2_eq, eRad7m4_eq, eRad7m6_eq, eRad8m0_eq, eRad8m2_eq, eRad8m4_eq, eRad8m6_eq, eRad8m8_eq,
    eWave0_eq, eWave2_eq, eWave4_eq, eWave6_eq, eWave8_eq, A_eq, P_eq, X_eq, W_eq]
  ring

theorem raw0_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw0.value u v z = (scale:ℝ) * price witness (83/100) (42874646285627/25000000000000) u v z := by
  simp only [raw0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow,
    constant0_eq u v z hl hu, varying0_eq u v z hl hu, price]
  simp only [x_eq, y_eq, t_eq, scale, Nat.cast_ofNat, pairT,
    show witness.c = (2460976411153/10000000000000) by rfl]
  ring

end

section
open RowCap1

theorem constant1_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    constant1.value u v z = (scale:ℝ) *
      ((1+witness.c*(1+z))*taylor (83/100) (42874646285627/25000000000000) z + witness.base z - 185.28753615) := by
  rw [base_eq z hl hu]
  simp only [constant1, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow, t_eq,
    scale, Nat.cast_ofNat, taylor, cubic, charge, show witness.c = (4412751013369/10000000000000) by rfl]
  ring

theorem varying1_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    varying1.value u v z = (scale:ℝ) * 20 * witness.lin z (pairT u) (pairT v) := by
  rw [linear_eq z (pairT u) (pairT v) hl hu]
  simp only [varying1, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, scale, Nat.cast_ofNat,
    modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode7m0, mode7m2, mode7m4, mode7m6, mode8m0, mode8m2, mode8m4, mode8m6, mode8m8,
    eRad1m0_eq, eRad2m0_eq, eRad2m2_eq, eRad3m0_eq, eRad3m2_eq, eRad4m0_eq, eRad4m2_eq, eRad4m4_eq, eRad5m0_eq, eRad5m2_eq, eRad5m4_eq, eRad6m0_eq, eRad6m2_eq, eRad6m4_eq, eRad6m6_eq, eRad7m0_eq, eRad7m2_eq, eRad7m4_eq, eRad7m6_eq, eRad8m0_eq, eRad8m2_eq, eRad8m4_eq, eRad8m6_eq, eRad8m8_eq,
    eWave0_eq, eWave2_eq, eWave4_eq, eWave6_eq, eWave8_eq, A_eq, P_eq, X_eq, W_eq]
  ring

theorem raw1_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw1.value u v z = (scale:ℝ) * price witness (83/100) (42874646285627/25000000000000) u v z := by
  simp only [raw1, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow,
    constant1_eq u v z hl hu, varying1_eq u v z hl hu, price]
  simp only [x_eq, y_eq, t_eq, scale, Nat.cast_ofNat, pairT,
    show witness.c = (4412751013369/10000000000000) by rfl]
  ring

end

theorem raw_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw.value u v z = (scale:ℝ) * 100 * mix (83/100) (43/50) z
      (price RowCap0.witness (83/100) (42874646285627/25000000000000) u v z)
      (price RowCap1.witness (83/100) (42874646285627/25000000000000) u v z) := by
  simp only [raw, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, t_eq,
    raw0_exact u v z hl hu, raw1_exact u v z hl hu, Nat.cast_ofNat, mix]
  ring

theorem aux_exact (u v z : ℝ) :
    projection.value u v z = (scale:ℝ) * checkSide u v z := by
  simp only [projection,Expr.v_mul,Expr.v_neg,Expr.v_add,Expr.v_lit,Expr.value_pow]
  simp only [A_eq, B_eq, P_eq, Q_eq, axisA, axisB, scale, Nat.cast_ofNat, checkSide]
  ring

theorem result : Row (83/100) (43/50) (43/50) (43/50) :=
  of_price (x := (13/25)) (y := (13/25)) (f := (42874646285627/25000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (RowCap0.ready (by norm_num) (by norm_num))
    (RowCap1.ready (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num)
    (fun u hx v hy z hz hd =>
    have hp : 0 < (scale:ℝ) := by norm_num [scale]
    have hg : CAP.Bernstein.pEval box negDet u v z ≤ 0 :=
      by simpa only [Nat.cast_one, one_mul] using
        (Poly.check_sound aux_ok u v z).symm.trans_le
          ((aux_exact u v z).trans_le (mul_nonpos_of_nonneg_of_nonpos hp.le hd))
    have hs := sign u v z hx hy hz hg
    have hl : -1 < z := by linarith [hz.1]
    have hu : z < 1 := by linarith [hz.2]
    nonneg_of_mul_nonneg_right
      ((mul_nonneg (Nat.cast_nonneg (α := ℝ) 100) hs).trans_eq
        ((Poly.check_sound raw_ok u v z).symm.trans (raw_exact u v z hl hu))) (by positivity))

end T22.Force.Sign0
