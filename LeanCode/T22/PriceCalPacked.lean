import T22.PriceCalCost

/-! The 640-row simultaneous price comparison with an independent
signed column for the stationary correction. -/
noncomputable section
namespace T22.Price.Cal
open Finset CAP
open Lanes (add Order add_spec Box)
set_option maxRecDepth 10000

structure Good (b : Box) (a : ℕ) : Prop where
  base : fits b.q = true
  coeff : ∀ i, fits (b.p i) = true
  tail : fitsExtra a = true

theorem fits_spec (c : ℕ) (h : fits c = true) :
    packSum 64 640 (slot 64 c) = c ∧ ∀ j, j < 640 → slot 64 c j < 2^29 :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  let e : packSum 64 640 (slot 64 c) = c :=
    packSum_slot 64 640 c (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp h1)
  ⟨e, slots_lt_of_and_hi 64 29 640 (slot 64 c) (by decide) (fun _ _ => slot_lt _ _ _)
    (by rw [e, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true h2)⟩

theorem fitsExtra_spec (c : ℕ) (h : fitsExtra c = true) :
    packSum 64 640 (slot 64 c) = c ∧ ∀ j, j < 640 → slot 64 c j < 2^36 :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  let e : packSum 64 640 (slot 64 c) = c :=
    packSum_slot 64 640 c (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp h1)
  ⟨e, slots_lt_of_and_hi 64 36 640 (slot 64 c) (by decide) (fun _ _ => slot_lt _ _ _)
    (by rw [e, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true h2)⟩

def flip (z : ℤ) (w : ℕ) : ℕ :=
  if z < 0 then (2^29-1) * ones 64 640 - w else w

def flipped (z : ℤ) (u : ℕ) : ℕ :=
  if z < 0 then 2^29-1-u else u

def mass (z : Order → ℤ) : ℕ := 2^30 + add fun i => (z i).natAbs

def off (z : Order → ℤ) (m : ℤ) : ℤ := 2^63 - m - (mass z : ℤ) * 2^28 - 3*2^16*2^35

def lane (z : Order → ℤ) (m : ℤ) (b : Box) (a : ℕ) (j : ℕ) : ℕ :=
  (off z m).toNat + (2^30 * slot 64 b.q j +
    ∑ i, (z i).natAbs * flipped (z i) (slot 64 (b.p i) j)) + 3*2^16 * slot 64 a j

def word (z : Order → ℤ) (m : ℤ) (b : Box) (a : ℕ) : ℕ :=
  (off z m).toNat * ones 64 640 + (2^30*b.q + add fun i => (z i).natAbs * flip (z i) (b.p i)) + 3*2^16 * a

def check (z : Order → ℤ) (m : ℤ) (b : Box) (a : ℕ) : Bool :=
  decide (0 ≤ off z m) &&
  Nat.blt ((off z m).toNat + mass z * 2^29 + 3*2^16*2^36) (1 <<< 64) &&
  Nat.beq (word z m b a &&& ((2^64 - 2^63) * ones 64 640)) (2^63 * ones 64 640)

variable {z : Order → ℤ} {m : ℤ} {b : Box} {j w a : ℕ}

theorem flip_eq (x : ℤ) (h : fits w = true) :
    packSum 64 640 (fun j => flipped x (slot 64 w j)) = flip x w :=
  if e : x < 0 then
    have hu : ∀ j, j < 640 → slot 64 w j ≤ 2^29-1 :=
      fun j hj => Nat.le_sub_one_of_lt ((fits_spec w h).2 j hj)
    have hg := packSum_sub 64 640 (fun _ => 2^29-1) (slot 64 w) hu
    by simp only [flipped,flip,if_pos e,← hg,(fits_spec w h).1,
      packSum_const 64 640 (2^29-1),← ones_eq 64 640 (by decide)]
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


theorem bound_digit (h : Good b a) (x : ℤ) (i : Order) (hj : j < 640) :
    flipped x (slot 64 (b.p i) j) < 2^29 :=
  if e : x < 0 then
    (if_pos e : flipped x (slot 64 (b.p i) j) = _).trans_lt
      ((Nat.sub_le _ _).trans_lt (by decide))
  else (if_neg e : flipped x (slot 64 (b.p i) j) = _).trans_lt
    ((fits_spec _ (h.coeff i)).2 j hj)

theorem lane_lt (h : Good b a) (hj : j < 640)
    (hu : (off z m).toNat + mass z * 2^29 + 3*2^16*2^36 < 2^64) : lane z m b a j < 2^64 :=
  have he := sum_le_sum (s := univ) fun i _ =>
    Nat.mul_le_mul_left (z i).natAbs (bound_digit h (z i) i hj).le
  have hb := Nat.mul_le_mul_left (2^30) ((fits_spec _ h.base).2 j hj).le
  (Nat.add_le_add (Nat.add_le_add_left (add_le_add hb he) (off z m).toNat)
    (Nat.mul_le_mul_left (3*2^16) ((fitsExtra_spec _ h.tail).2 j hj).le)).trans_lt
    (by simpa only [mass, add_spec, add_mul, sum_mul] using hu)

theorem word_eq (h : Good b a) (z : Order → ℤ) (m : ℤ) :
    packSum 64 640 (lane z m b a) = word z m b a := by
  unfold lane
  simp only [word,packSum_add,packSum_const 64 640 (off z m).toNat,packSum_mul,packSum_sum,
    (fits_spec _ h.base).1,(fitsExtra_spec _ h.tail).1,flip_eq _ (h.coeff _),add_spec,← ones_eq 64 640 (by decide)]


theorem lane_score (h : Good b a) (ho : 0 ≤ off z m) (j : Row) :
    (lane z m b a j:ℤ) =
      2^63 - m + points z (fun i => val (b.p i) j) (val b.q j) (extraVal a j) :=
  have he (i : Order) := signed (z i) _ ((fits_spec _ (h.coeff i)).2 j j.isLt)
  by
    simp only [lane, Nat.cast_add, Int.toNat_of_nonneg ho, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,points,score,val,extraVal]
    simp only [Nat.cast_mul] at he
    simp only [he,sum_add_distrib,← sum_mul,off,mass,add_spec,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
    ring


theorem sound (hb : Good b a) (h : check z m b a = true) (j : Row) :
    m ≤ points z (fun i => val (b.p i) j) (val b.q j) (extraVal a j) :=
  let ⟨hk,hb'⟩ := Bool.and_eq_true_iff.mp h
  let ⟨ho,hu⟩ := Bool.and_eq_true_iff.mp hk
  have hs := slots_bounds_of_and_hi 64 63 640 (2^63) (lane z m b a)
    (by decide) (by decide)
    (fun _ hj => lane_lt hb hj (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp hu))
    (by rw [word_eq hb, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true hb')
    j j.isLt
  have he := lane_score (z := z) (m := m) hb (of_decide_eq_true ho) j
  by omega

end T22.Price.Cal

