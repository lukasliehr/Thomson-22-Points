import T22.ParamOuterTable
import T22.ParamChordBank
import T22.RankCalBases

/-! A single high-bit check covers all 640 score comparisons. Nonnegative
length multipliers use complemented lanes, so no lane borrows from another. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open CAP Finset
open Cal (basis Row val fits_spec signed flipped flip_eq mass Accurate)
open Lanes (Order add_spec)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def points (z p : Order → ℤ) (q : ℤ) (A B : ℕ) (u v : ℤ) :=
  Price.score z p q - ((A:ℤ) * u + B * v)

def lane (z : Order → ℤ) (m : ℤ) (d A B j : ℕ) :=
  (offset z m A B).toNat +
    (2^30 * slot 64 (basis d).q j + ∑ i, (z i).natAbs * flipped (z i) (slot 64 ((basis d).p i) j)) +
      (A * slot 64 (info d).upper j + B * slot 64 (info d).lower j)

variable {d A B : ℕ} {z : Order → ℤ} {m : ℤ}

theorem Certified.upper (hc : Certified d) : Cal.fits (info d).upper = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1

theorem Certified.lower (hc : Certified d) : Cal.fits (info d).lower = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).2

theorem lane_lt (ha : Accurate d) (hc : Certified d) {j : ℕ} (hj : j < 640)
    (hu : (offset z m A B).toNat + mass z*2^29 + (A+B)*2^29 < 2^64) :
    lane z m d A B j < 2^64 :=
  have h0 : Cal.Good (basis d) 0 := ⟨ha.base,ha.coeff,by decide +kernel⟩
  have he := sum_le_sum (s := univ) fun i _ =>
    Nat.mul_le_mul_left (z i).natAbs (Cal.bound_digit h0 (z i) i hj).le
  have hb := Nat.mul_le_mul_left (2^30) ((fits_spec _ ha.base).2 j hj).le
  have hU := Nat.mul_le_mul_left A ((fits_spec _ hc.upper).2 j hj).le
  have hV := Nat.mul_le_mul_left B ((fits_spec _ hc.lower).2 j hj).le
  (add_le_add (Nat.add_le_add_left (add_le_add hb he) (offset z m A B).toNat)
    (add_le_add hU hV)).trans_lt (by simpa only [mass,add_spec,add_mul,sum_mul] using hu)

theorem word_eq (ha : Accurate d) (hc : Certified d) (z : Order → ℤ) (m : ℤ) (A B : ℕ) :
    packSum 64 640 (lane z m d A B) = packedWord z m (basis d) (info d) A B := by
  unfold lane
  simp only [packedWord,packSum_add,packSum_const 64 640 (offset z m A B).toNat,
    packSum_mul,packSum_sum,(fits_spec _ ha.base).1,(fits_spec _ hc.upper).1,
    (fits_spec _ hc.lower).1,flip_eq _ (ha.coeff _),add_spec,← ones_eq 64 640 (by decide)]

theorem lane_score (ha : Accurate d) (ho : 0 ≤ offset z m A B) (j : Row) :
    (lane z m d A B j:ℤ) =
      2^63 - m + points z (fun i => val ((basis d).p i) j) (val (basis d).q j) A B
        (length (info d).upper j) (length (info d).lower j) :=
  have he (i : Order) := signed (z i) _ ((fits_spec _ (ha.coeff i)).2 j j.isLt)
  by
    simp only [lane,Nat.cast_add,Int.toNat_of_nonneg ho,Nat.cast_sum,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,points,score,Cal.val,length]
    simp only [Nat.cast_mul] at he
    simp only [he,sum_add_distrib,← sum_mul,offset,mass,add_spec,Nat.cast_add,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_sum]
    ring

theorem range_of_check (h : check z m d A B = true) : 4 ≤ d ∧ d < 49 :=
  let k := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1).1
  ⟨Nat.ble_eq.mp k.1,Nat.blt_eq.mp k.2⟩

theorem score_of_check (h : check z m d A B = true) (j : Row) :
    m ≤ points z (fun i => val ((basis d).p i) j) (val (basis d).q j) A B
      (length (info d).upper j) (length (info d).lower j) :=
  have hd := range_of_check h
  have ha := Cal.accurate hd.2
  have hc := certified hd.1 hd.2
  let ⟨hk,hb⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hx,hu⟩ := Bool.and_eq_true_iff.mp hk
  have ho := (Bool.and_eq_true_iff.mp hx).2
  have hs := slots_bounds_of_and_hi 64 63 640 (2^63) (lane z m d A B)
    (by decide) (by decide)
    (fun _ hj => lane_lt ha hc hj (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp hu))
    (by rw [word_eq ha hc, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true hb)
    j j.isLt
  have he := lane_score (z := z) (m := m) (A := A) (B := B) ha (of_decide_eq_true ho) j
  by omega

end T22.Price.Chart.Nonedge
