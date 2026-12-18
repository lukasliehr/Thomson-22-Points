import T22.PriceLimits
import T22.PricePacked
import T22.PriceShared

/-! Reduction of the insertion branch to finite integer comparisons.
All 70 shared domains and all 35,840 Bernstein rows are checked once. -/
noncomputable section
namespace T22.Price.Lanes
open T22.Price.Basis Finset T22.Rank

theorem inside {z : TypeKey} {t r : ℝ} (hz : z.admissible)
    (ht : t ∈ Set.Icc z.lower z.upper) (hr : 0 < r) (e : r^2 = 2-2*t) :
    inBox (shared z.index) r :=
  let b := shared z.index
  let ⟨hh,hl,hu⟩ := all_bounds z hz
  have hp : (0:ℝ) ≤ 10^9*r := by positivity
  have he : (10^9*r)^2 = (10^9:ℝ)^2*(2-2*t) := (mul_pow _ _ _).trans (congrArg _ e)
  have hlo : (lo b:ℝ) ≤ 10^9*r :=
    le_of_not_gt fun h => (sq_lt_sq₀ hp (hp.trans h.le) |>.mpr h).not_ge
      (hl.trans ((mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) _) (sq_nonneg _)).trans_eq he.symm))
  have hhi : 10^9*r ≤ (hi b:ℝ) :=
    (sq_le_sq₀ hp hh).mp (he.trans_le ((mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left ht.1 (by norm_num)) _) (sq_nonneg _)).trans hu))
  show (cut b 0:ℝ) ≤ grid*r ∧ grid*r ≤ cut b 32 from by
    norm_num only [cut,grid,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
      Int.cast_ofNat,Nat.cast_zero,Nat.cast_ofNat]
    constructor <;> linarith only [hlo,hhi]


theorem interval_bound {z : TypeKey} {m : ℤ} {t r : ℝ} {F : Factors 7}
    {i j : Label} (hz : z.admissible) (ht : t ∈ Set.Icc z.lower z.upper)
    (hr : 0 < r) (e : r^2 = 2-2*t)
    (h : check (fun k => gram F k i j) m (shared z.index) = true) :
    (m:ℝ)/2^56 ≤ r⁻¹ - 2 * (∑ k, (gram F k i j:ℝ)*leg (k.val+1) t) / 2^30 :=
  have he : 1-r^2/2 = t := by linarith only [e]
  have hraw := packed_price (shared_good _) hr (inside hz ht hr e) h
  by
    rw [he,← mul_sum] at hraw
    linarith only [hraw]

end T22.Price.Lanes

namespace T22.Price
open Finset Rank

abbrev ZPairs := Label → Label → ℤ

structure Record where
  F : Factors 7
  arc : ZPairs
  loss : ZPairs
  A : ℤ
  B : ℤ
  C : ℤ
  minPair : ZPairs
  minStar : Label → ℤ

def Record.sheet (w : Record) : Sheet :=
  ⟨w.F,⟨fun i j => w.arc i j/2^30, fun i j => w.loss i j/2^30,
    w.A/2^30,w.B/2^30,w.C/2^30⟩, fun i j => w.minPair i j/2^56,
    fun i => w.minStar i/2^30⟩

def Record.cost (w : Record) (i j : Label) (z : TypeKey) : ℤ :=
  w.minPair i j + 2^26 * ((if z.weak then w.arc i j + w.arc j i else 0) + z.gone * w.loss i j)


open scoped Classical in
def Record.sumLoss (w : Record) (q : ℕ) (v : Label) (s : Finset Label) : ℤ :=
  pairs fun i j => if touches q v s i j then w.loss i j else 0

def Record.localCost (w : Record) (q : ℕ) (v : Label) (s : Finset Label) : ℤ :=
  (∑ j ∈ s, w.arc v j) + w.sumLoss q v s + w.A * Star.extreme q v s + (w.C-w.B)*s.card

def Record.total (w : Record) : ℤ :=
  pairs w.minPair + 2^26 * ((∑ i, w.minStar i) - 5*w.A + 2*w.B - 12*w.C - traceZ w.F)

structure Valid (q : ℕ) (w : Record) : Prop where
  pos : 0 ≤ w.A ∧ 0 ≤ w.B ∧ 0 ≤ w.C
  pair : ∀ i j, i < j → ∀ z : TypeKey, z.allowed q i j →
    Lanes.check (fun k => gram w.F k i j) (w.cost i j z) (Lanes.shared z.index) = true
  star : ∀ i s, Star.allowed q i s → w.minStar i ≤ w.localCost q i s
  total : 18528753615*2^56 < 100000000*w.total

theorem cost_scaled (w : Record) (i j : Label) (z : TypeKey) :
    w.sheet.pairLo i j + correction w.sheet.prices i j z = (w.cost i j z:ℝ)/2^56 := by
  cases h : z.weak <;> simp only [Record.cost, correction, Record.sheet,h,Bool.false_eq_true,if_true,
    if_false,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat, Int.cast_zero,Int.cast_natCast] <;> ring


open scoped Classical in
theorem loss_scaled (w : Record) (q : ℕ) (v : Label) (s : Finset Label) :
    pairs (due q w.sheet.prices v s) = (w.sumLoss q v s : ℝ)/2^30 := by
  simp only [pairs,due,Record.sheet, Record.sumLoss,Int.cast_sum, Int.cast_ite, Int.cast_zero,
    sum_div,ite_div,zero_div]

theorem star_scaled (w : Record) (q : ℕ) (v : Label) (s : Finset Label) :
    star q w.sheet.prices v s = (w.localCost q v s:ℝ)/2^30 := by
  rw [star, loss_scaled]
  simp only [Record.sheet,Record.localCost,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_sum,Int.cast_natCast,← sum_div]
  ring

theorem pair_scaled (f : ZPairs) :
    pairs (fun i j => (f i j:ℝ)/2^56) = ((pairs f:ℤ):ℝ)/2^56 := by
  simp only [pairs, Int.cast_sum,Int.cast_ite, Int.cast_zero,sum_div,ite_div, zero_div]

theorem total_scaled (w : Record) : w.sheet.total = (w.total:ℝ)/2^56 := by
  simp only [Sheet.total,Record.sheet,pair_scaled,bonus,Record.total, Int.cast_add,Int.cast_mul,
    Int.cast_sub,Int.cast_sum,Int.cast_pow,Int.cast_ofNat,← sum_div]
  ring


theorem approved {w : Record} {q : ℕ} (hw : Valid q w) : Approved q w.sheet :=
  have pos : Positive w.sheet.prices :=
    ⟨div_nonneg (Int.cast_nonneg hw.pos.1) (by norm_num),
     div_nonneg (Int.cast_nonneg hw.pos.2.1) (by norm_num),
     div_nonneg (Int.cast_nonneg hw.pos.2.2) (by norm_num)⟩
  have stars : StarCheck q w.sheet := ⟨pos,fun i s hs =>
    (div_le_div_of_nonneg_right (Int.cast_le (R := ℝ) |>.mpr (hw.star i s hs))
      (show (0:ℝ) ≤ 2^30 by norm_num)).trans_eq (star_scaled w q i s).symm⟩
  have ht : 18528753615*(2:ℝ)^56 < 100000000*w.total := by exact_mod_cast hw.total
  have hu : ceiling < w.sheet.total := by rw [total_scaled, ceiling]; linarith only [ht]
  ⟨stars,fun i j hij z hz _ _ ht hr e => (cost_scaled w i j z).trans_le
    (Lanes.interval_bound hz.1 ht hr e (hw.pair i j hij z hz)),hu⟩

def Records := ∀ q, Census.split.has q → ¬Census.weak.has q → ∃ w, Valid q w

theorem certificates (h : Records) : Certificates :=
  fun q hi ho => let ⟨_,hw⟩ := h q hi ho
                 ⟨_,approved hw⟩

end T22.Price
