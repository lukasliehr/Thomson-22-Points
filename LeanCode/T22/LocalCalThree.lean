import T22.PriceFreshCal
import T22.RankCalAll
import T22.LocalThree

/-! A calibrated certificate with the sharpened defect budget. The
same rank polynomial, packed chord table and full star enumeration
are used. Only the three-slot total and its analytic proof change. -/
noncomputable section
namespace T22.Price.Fresh
open Finset Rank Rank.Labels CAP CAP.Enum Census Replay
open T22.Packed.Fast (addUp diag)
open Speed (pair_value stars_value)

def total3 (p : Payload) :=
  let w := addUp 22 fun i => addUp 22 (Speed.pairWord p i)
  let h := addUp 22 (slot 40 p.stars)
  Nat.blt (Nat.add (Nat.mul 18528753615 (2^56))
    (Nat.mul 100000000 (Nat.add (3*2^16*62913088177) (Nat.add (Nat.mul 484 (2^63))
      (Nat.mul (2^26) (22*2^39 + 3*p.A + 12*p.C + Lanes.add (fun k => diag (matrix p k))))))))
    (Nat.mul 100000000 (Nat.add w
      (Nat.mul (2^26) (h + 2*p.B + 7*22*34359738368))))

def three (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && total3 p &&
    RefStars.stars q p w && RefCal.allOK q p

theorem total3_ok {p : Payload} (h : total3 p = true) :
    18528753615*2^56 <
      100000000*((record p).total + 2*2^26*(record p).A + 3*2^16*Cal.constant) := by
  have e := (Int.ofNat_lt.mpr (Nat.blt_eq.mp h))
  simp only [Nat.mul_eq,Nat.add_eq] at e
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pair_value,stars_value] at e
  have hd := diagonal_eq p
  simp only [diagonal] at hd
  simp only [Record.total,Cal.constant]
  simp only [Lanes.add_spec,Nat.cast_sum] at e hd
  rw [show (record p).A = (p.A:ℤ) from rfl,show (record p).B = (p.B:ℤ) from rfl,
    show (record p).C = (p.C:ℤ) from rfl]
  linarith only [e,hd]

theorem ledger3 {p : Payload} (h : total3 p = true) :
    ceiling < (record p).sheet.total + 2*(record p).sheet.prices.A + 3*Scalar.base ceiling := by
  have ht : 18528753615*(2:ℝ)^56 < 100000000*((record p).total +
      2*(2:ℝ)^26*(record p).A + (3:ℝ)*2^16*Cal.constant) := by exact_mod_cast total3_ok h
  rw [total_scaled,show (record p).sheet.prices.A = ((record p).A:ℝ)/2^30 from rfl]
  unfold ceiling at *
  linarith only [ht,show (Cal.constant:ℝ)/2^40 ≤ Scalar.base 185.28753615 from Cal.const_le]

variable {Y : Config} {q : ℕ}

theorem sharpen (hs : State Y q) (hd : Three.ThreeBound Y) {p : Prices}
    (hp : Positive p) (hw : Admissible q (actual Y q)) :
    (∑ i, star q p i (actual Y q i)) + bonus p + 2*p.A ≤
      pairs (rebate q (actual Y q) p) := by
  have ev : (∑ i, (Star.extreme q i (actual Y q i):ℝ)) ≤ 3 := by
    exact_mod_cast (extreme_actual hs).trans_le hd
  have w₁ : 2 ≤ ∑ i, ((actual Y q i).card : ℝ) := by exact_mod_cast hw.least
  have w₂ : (∑ i, ((actual Y q i).card : ℝ)) ≤ 12 := by exact_mod_cast hw.most
  unfold bonus
  linarith only [cancellation p hw, mul_le_mul_of_nonneg_left ev hp.a,
    mul_le_mul_of_nonneg_left w₁ hp.b,mul_le_mul_of_nonneg_left w₂ hp.c]

theorem compare3 {s : Sheet} (hr : StarCheck q s) (ht : adjusted q s)
    (hy : State Y q) (hb : Compatible Y q) (hn : ¬ Full Y q) (hd : Three.ThreeBound Y) :
    s.total + 2*s.prices.A + 3*Scalar.base ceiling ≤ energy Y + 3*(energy Y - ceiling) := by
  have hw := admissible_stars hy hb hn
  have hx := sum_le_sum (s := univ) fun i _ => hr.lower i (actual Y q i) (hw.localChoice i)
  have hl : (∑ i, s.starLo i) + bonus s.prices + 2*s.prices.A ≤
      pairs (rebate q (actual Y q) s.prices) :=
    (add_le_add_left (add_le_add_left hx _) _).trans (sharpen hy hd hr.positive hw)
  have hp := (pairs_add _ _).symm.trans_le
    ((pairs_mono (calibrated_pair ht hy hb)).trans_eq (calibrated_total q s Y))
  have hu := Aug.estimate hy.minimal.1 (Census.rank_spectral hy ceiling)
  have hz := zonal_trace s.F hy.minimal.1 (by decide)
  unfold Sheet.total
  linarith only [hl,hp,hu,hz]

theorem three_excludes {q w : ℕ} {p : Payload} (h : three q p w = true)
    (Y : Config) (hs : State Y q) (hb : Compatible Y q) (hn : ¬Full Y q)
    (hd : Three.ThreeBound Y) : False := by
  let ⟨k,e⟩ := Bool.and_eq_true_iff.mp h
  let ⟨d,s⟩ := Bool.and_eq_true_iff.mp k
  let ⟨b,t⟩ := Bool.and_eq_true_iff.mp d
  have hg : q < 2^234 := (Nat.blt_eq.mp b).trans_eq (Nat.one_shiftLeft _)
  have hu := Speed.ok hg (RefStars.sound hg s)
  have hAll := (Cal.Light.allOK_eq hg p).symm.trans ((RefCal.allOK_eq q p).symm.trans e)
  let z := record p
  have hp : Positive z.sheet.prices :=
    ⟨div_nonneg (Int.cast_nonneg (Int.natCast_nonneg _)) (by norm_num),
     div_nonneg (Int.cast_nonneg (Int.natCast_nonneg _)) (by norm_num),
     div_nonneg (Int.cast_nonneg (Int.natCast_nonneg _)) (by norm_num)⟩
  have ha : StarCheck q z.sheet := ⟨hp,fun i v hv =>
    (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr (hu i v hv))
      (show (0:ℝ) ≤ 2^30 by norm_num)).trans_eq (star_scaled z q i v).symm⟩
  have hh : adjusted q z.sheet := by
    intro i j hij v hv x y hx hy he
    have raw := ((Bool.or_eq_true _ _).mp (allPairs_sound hAll i j)).resolve_left
      (fun f => Bool.false_ne_true (((Bool.not_eq_true' _).mp f).symm.trans (Nat.blt_eq.mpr hij)))
    have a := Cal.Batch.pair_sound raw v hv
    exact (cost_scaled z i j v).trans_le (Cal.local_bound Cal.bank a.1 hv.1 a.2 hx hy he)
  have hf := compare3 ha hh hs hb hn hd
  linarith only [ledger3 t, hf, hs.bound]

end T22.Price.Fresh
#print axioms T22.Price.Fresh.three_excludes
