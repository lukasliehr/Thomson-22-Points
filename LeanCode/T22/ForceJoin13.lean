import T22.ForceExpr13
import T22.ForceExactAxes
import T22.ForceRowFree11
import T22.ForceRowFree12

open T22.Force.Poly T22.Force.Exact
noncomputable section
namespace T22.Force.Sign13
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option Elab.async false

section
open RowFree11

theorem constant0_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    constant0.value u v z = (scale:ℝ) *
      ((1+witness.c*(1+z))*taylor (5749/10000) (54226235272797/50000000000000) z + witness.base z - 185.28753615) := by
  rw [base_eq z hl hu]
  simp only [constant0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow, t_eq,
    scale, Nat.cast_ofNat, taylor, cubic, charge, show witness.c = (-842037321171/5000000000000) by rfl]
  ring

theorem varying0_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    varying0.value u v z = (scale:ℝ) * 20 * witness.lin z (pairT u) (pairT v) := by
  rw [linear_eq z (pairT u) (pairT v) hl hu]
  simp only [varying0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, scale, Nat.cast_ofNat,
    modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode7m0, mode7m2, mode7m4, mode7m6, mode10m0, mode10m2, mode10m4, mode10m6, mode10m8, mode10m10, mode11m0, mode11m2, mode11m4, mode11m6, mode11m8, mode11m10, mode12m0, mode12m2, mode12m4, mode12m6, mode12m8, mode12m10, mode12m12, mode13m0, mode13m2, mode13m4, mode13m6, mode13m8, mode13m10, mode13m12, mode14m0, mode14m2, mode14m4, mode14m6, mode14m8, mode14m10, mode14m12, mode14m14,
    eRad1m0_eq, eRad2m0_eq, eRad2m2_eq, eRad3m0_eq, eRad3m2_eq, eRad4m0_eq, eRad4m2_eq, eRad4m4_eq, eRad5m0_eq, eRad5m2_eq, eRad5m4_eq, eRad6m0_eq, eRad6m2_eq, eRad6m4_eq, eRad6m6_eq, eRad7m0_eq, eRad7m2_eq, eRad7m4_eq, eRad7m6_eq, eRad10m0_eq, eRad10m2_eq, eRad10m4_eq, eRad10m6_eq, eRad10m8_eq, eRad10m10_eq, eRad11m0_eq, eRad11m2_eq, eRad11m4_eq, eRad11m6_eq, eRad11m8_eq, eRad11m10_eq, eRad12m0_eq, eRad12m2_eq, eRad12m4_eq, eRad12m6_eq, eRad12m8_eq, eRad12m10_eq, eRad12m12_eq, eRad13m0_eq, eRad13m2_eq, eRad13m4_eq, eRad13m6_eq, eRad13m8_eq, eRad13m10_eq, eRad13m12_eq, eRad14m0_eq, eRad14m2_eq, eRad14m4_eq, eRad14m6_eq, eRad14m8_eq, eRad14m10_eq, eRad14m12_eq, eRad14m14_eq,
    eWave0_eq, eWave2_eq, eWave4_eq, eWave6_eq, eWave8_eq, eWave10_eq, eWave12_eq, eWave14_eq, A_eq, P_eq, X_eq, W_eq]
  ring

theorem raw0_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw0.value u v z = (scale:ℝ) * price witness (5749/10000) (54226235272797/50000000000000) u v z := by
  simp only [raw0, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow,
    constant0_eq u v z hl hu, varying0_eq u v z hl hu, price]
  simp only [x_eq, y_eq, t_eq, scale, Nat.cast_ofNat, pairT,
    show witness.c = (-842037321171/5000000000000) by rfl]
  ring

end

section
open RowFree12

theorem constant1_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    constant1.value u v z = (scale:ℝ) *
      ((1+witness.c*(1+z))*taylor (5749/10000) (54226235272797/50000000000000) z + witness.base z - 185.28753615) := by
  rw [base_eq z hl hu]
  simp only [constant1, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow, t_eq,
    scale, Nat.cast_ofNat, taylor, cubic, charge, show witness.c = (-1688313169367/10000000000000) by rfl]
  ring

theorem varying1_eq (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    varying1.value u v z = (scale:ℝ) * 20 * witness.lin z (pairT u) (pairT v) := by
  rw [linear_eq z (pairT u) (pairT v) hl hu]
  simp only [varying1, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, scale, Nat.cast_ofNat,
    modeSum, mode1m0, mode2m0, mode2m2, mode3m0, mode3m2, mode4m0, mode4m2, mode4m4, mode5m0, mode5m2, mode5m4, mode6m0, mode6m2, mode6m4, mode6m6, mode7m0, mode7m2, mode7m4, mode7m6, mode10m0, mode10m2, mode10m4, mode10m6, mode10m8, mode10m10, mode11m0, mode11m2, mode11m4, mode11m6, mode11m8, mode11m10, mode12m0, mode12m2, mode12m4, mode12m6, mode12m8, mode12m10, mode12m12, mode13m0, mode13m2, mode13m4, mode13m6, mode13m8, mode13m10, mode13m12, mode14m0, mode14m2, mode14m4, mode14m6, mode14m8, mode14m10, mode14m12, mode14m14,
    eRad1m0_eq, eRad2m0_eq, eRad2m2_eq, eRad3m0_eq, eRad3m2_eq, eRad4m0_eq, eRad4m2_eq, eRad4m4_eq, eRad5m0_eq, eRad5m2_eq, eRad5m4_eq, eRad6m0_eq, eRad6m2_eq, eRad6m4_eq, eRad6m6_eq, eRad7m0_eq, eRad7m2_eq, eRad7m4_eq, eRad7m6_eq, eRad10m0_eq, eRad10m2_eq, eRad10m4_eq, eRad10m6_eq, eRad10m8_eq, eRad10m10_eq, eRad11m0_eq, eRad11m2_eq, eRad11m4_eq, eRad11m6_eq, eRad11m8_eq, eRad11m10_eq, eRad12m0_eq, eRad12m2_eq, eRad12m4_eq, eRad12m6_eq, eRad12m8_eq, eRad12m10_eq, eRad12m12_eq, eRad13m0_eq, eRad13m2_eq, eRad13m4_eq, eRad13m6_eq, eRad13m8_eq, eRad13m10_eq, eRad13m12_eq, eRad14m0_eq, eRad14m2_eq, eRad14m4_eq, eRad14m6_eq, eRad14m8_eq, eRad14m10_eq, eRad14m12_eq, eRad14m14_eq,
    eWave0_eq, eWave2_eq, eWave4_eq, eWave6_eq, eWave8_eq, eWave10_eq, eWave12_eq, eWave14_eq, A_eq, P_eq, X_eq, W_eq]
  ring

theorem raw1_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw1.value u v z = (scale:ℝ) * price witness (5749/10000) (54226235272797/50000000000000) u v z := by
  simp only [raw1, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, Expr.value_pow,
    constant1_eq u v z hl hu, varying1_eq u v z hl hu, price]
  simp only [x_eq, y_eq, t_eq, scale, Nat.cast_ofNat, pairT,
    show witness.c = (-1688313169367/10000000000000) by rfl]
  ring

end

theorem raw_exact (u v z : ℝ) (hl : -1 < z) (hu : z < 1) :
    raw.value u v z = (scale:ℝ) * 10000 * mix (5749/10000) (313/500) z
      (price RowFree11.witness (5749/10000) (54226235272797/50000000000000) u v z)
      (price RowFree12.witness (5749/10000) (54226235272797/50000000000000) u v z) := by
  simp only [raw, Expr.v_mul, Expr.v_neg, Expr.v_add, Expr.v_lit, t_eq,
    raw0_exact u v z hl hu, raw1_exact u v z hl hu, Nat.cast_ofNat, mix]
  ring

theorem aux_exact (u v z : ℝ) :
    projection.value u v z = (scale:ℝ) * checkSide u v z := by
  simp only [projection,Expr.v_mul,Expr.v_neg,Expr.v_add,Expr.v_lit,Expr.value_pow]
  simp only [A_eq, B_eq, P_eq, Q_eq, axisA, axisB, scale, Nat.cast_ofNat, checkSide]
  ring

theorem result : Row (5749/10000) (313/500) (19/40) (159/200) :=
  of_price (x := (128/125)) (y := (16/25)) (f := (54226235272797/50000000000000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (RowFree11.ready (by norm_num) (by norm_num))
    (RowFree12.ready (by norm_num) (by norm_num))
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
      ((mul_nonneg (Nat.cast_nonneg (α := ℝ) 10000) hs).trans_eq
        ((Poly.check_sound raw_ok u v z).symm.trans (raw_exact u v z hl hu))) (by positivity))

end T22.Force.Sign13
