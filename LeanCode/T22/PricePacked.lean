import T22.PriceTable

/-! A 64-bit packed lane comparison, following the packed column technique
of N15 and N16. The complementary digit implements the correct rounding
for negative Gram coefficients. Each check covers all 512 rows. -/
noncomputable section
namespace T22.Price.Lanes
open Finset CAP
set_option maxRecDepth 5000

def flip (z : ℤ) (w : ℕ) : ℕ :=
  if z < 0 then (2^29-1) * ones 64 512 - w else w

def flipped (z : ℤ) (u : ℕ) : ℕ :=
  if z < 0 then 2^29-1-u else u

def mass (z : Order → ℤ) : ℕ := 2^30 + add fun i => (z i).natAbs

def off (z : Order → ℤ) (m : ℤ) : ℤ := 2^63 - m - (mass z : ℤ) * 2^28

def lane (z : Order → ℤ) (m : ℤ) (b : Box) (j : ℕ) : ℕ :=
  (off z m).toNat + (2^30 * slot 64 b.q j +
    ∑ i, (z i).natAbs * flipped (z i) (slot 64 (b.p i) j))

def word (z : Order → ℤ) (m : ℤ) (b : Box) : ℕ :=
  (off z m).toNat * ones 64 512 + (2^30*b.q + add fun i => (z i).natAbs * flip (z i) (b.p i))

def check (z : Order → ℤ) (m : ℤ) (b : Box) : Bool :=
  decide (0 ≤ off z m) &&
  Nat.blt ((off z m).toNat + mass z * 2^29) (1 <<< 64) &&
  Nat.beq (word z m b &&& ((2^64 - 2^63) * ones 64 512)) (2^63 * ones 64 512)

variable {z : Order → ℤ} {m : ℤ} {b : Box} {j w : ℕ}

theorem flip_eq (x : ℤ) (h : fits w = true) :
    packSum 64 512 (fun j => flipped x (slot 64 w j)) = flip x w :=
  if e : x < 0 then
    have hu : ∀ j, j < 512 → slot 64 w j ≤ 2^29-1 :=
      fun j hj => Nat.le_sub_one_of_lt ((fits_spec w h).2 j hj)
    have hg := packSum_sub 64 512 (fun _ => 2^29-1) (slot 64 w) hu
    by simp only [flipped,flip,if_pos e,← hg,(fits_spec w h).1,
      packSum_const 64 512 (2^29-1),← ones_eq 64 512 (by decide)]
  else by simpa only [flipped,flip,if_neg e] using! (fits_spec w h).1

theorem signed (x : ℤ) (u : ℕ) (h : u < 2^29) :
    ((x.natAbs * flipped x u : ℕ):ℤ) =
       x * ((u:ℤ) - 2^28) + min 0 x + x.natAbs * 2^28 :=
  (le_total 0 x).elim
    (fun e => by
      simp only [flipped,if_neg e.not_gt,Nat.cast_mul,Int.natCast_natAbs,
        abs_of_nonneg e,min_eq_left e]
      ring)
    (fun e => if hn : x < 0 then by
      simp only [flipped,if_pos hn,Nat.cast_mul,Nat.cast_sub (Nat.le_sub_one_of_lt h),
        Nat.cast_sub (show 1 ≤ (2:ℕ)^29 by decide), Nat.cast_one, Nat.cast_pow,
        Nat.cast_ofNat,Int.natCast_natAbs,abs_of_nonpos e,min_eq_right e]
      ring
    else by simp [le_antisymm e (le_of_not_gt hn)])


theorem Good.base (h : Good b) : fits b.q = true :=
  (Bool.and_eq_true_iff.mp h.sized).1

theorem Good.coeff (h : Good b) (i : Order) : fits (b.p i) = true :=
  every_spec (Bool.and_eq_true_iff.mp h.sized).2 i

theorem bound_digit (h : Good b) (x : ℤ) (i : Order) (hj : j < 512) :
    flipped x (slot 64 (b.p i) j) < 2^29 :=
  if e : x < 0 then
    (if_pos e : flipped x (slot 64 (b.p i) j) = _).trans_lt
      ((Nat.sub_le _ _).trans_lt (by decide))
  else (if_neg e : flipped x (slot 64 (b.p i) j) = _).trans_lt
    ((fits_spec _ (h.coeff i)).2 j hj)

theorem lane_lt (h : Good b) (hj : j < 512)
    (hu : (off z m).toNat + mass z * 2^29 < 2^64) : lane z m b j < 2^64 :=
  have he := sum_le_sum (s := univ) fun i _ =>
    Nat.mul_le_mul_left (z i).natAbs (bound_digit h (z i) i hj).le
  have hb := Nat.mul_le_mul_left (2^30) ((fits_spec _ h.base).2 j hj).le
  (Nat.add_le_add_left (add_le_add hb he) (off z m).toNat).trans_lt
    (by simpa only [mass, add_spec, add_mul, sum_mul] using hu)

theorem word_eq (h : Good b) (z : Order → ℤ) (m : ℤ) :
    packSum 64 512 (lane z m b) = word z m b := by
  unfold lane
  simp only [word,packSum_add,packSum_const 64 512 (off z m).toNat,packSum_mul,packSum_sum,
    (fits_spec _ h.base).1,flip_eq _ (h.coeff _),add_spec,← ones_eq 64 512 (by decide)]


theorem lane_score (h : Good b) (ho : 0 ≤ off z m) (j : Row) :
    (lane z m b j:ℤ) =
      2^63 - m + score z (fun i => val (b.p i) j) (val b.q j) :=
  have he (i : Order) := signed (z i) _ ((fits_spec _ (h.coeff i)).2 j j.isLt)
  by
    simp only [lane, Nat.cast_add, Int.toNat_of_nonneg ho, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,score,val]
    simp only [Nat.cast_mul] at he
    simp only [he,sum_add_distrib,← sum_mul,off,mass,add_spec,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
    ring


theorem sound (hb : Good b) (h : check z m b = true) (j : Row) :
    m ≤ score z (fun i => val (b.p i) j) (val b.q j) :=
  let ⟨hk,hb'⟩ := Bool.and_eq_true_iff.mp h
  let ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hk
  have hs := slots_bounds_of_and_hi 64 63 512 (2^63) (lane z m b)
    (by decide) (by decide)
    (fun _ hj => lane_lt hb hj (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp hu))
    (by rw [word_eq hb, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true hb')
    j j.isLt
  have he := lane_score (z := z) (m := m) hb (of_decide_eq_true ho) j
  by omega

theorem packed_price {r : ℝ} (hb : Good b) (hr : 0 < r) (hbox : inBox b r)
    (h : check z m b = true) :
    (m:ℝ) + 2^26 * (∑ i, 2 * ((z i : ℝ) * Rank.leg (i.val+1) (1-r^2/2))) ≤ 2^56 * r⁻¹ :=
  let ⟨s,⟨T⟩⟩ := covered hb hbox
  price_le T hr z (fun j => sound hb h (row s j))

end T22.Price.Lanes
