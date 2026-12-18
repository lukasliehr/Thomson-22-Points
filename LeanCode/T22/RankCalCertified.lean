import T22.RankCalSound

/-! Every entry satisfies both directed rounding inequalities after
converting the biased, packed comparison into ordinary signed arithmetic. -/
noncomputable section
namespace T22.Price.Cal.Coeff
open T22.Price.Cal.Core 
open T22.Price.Lanes (Box left right cut lo hi every idx Order)
open CAP.Enum CAP

def narrow (b : Box) : Prop :=
  0 ≤ b.lo ∧ b.lo ≤ b.hi ∧ b.hi ≤ 2^31

theorem right_scale {x y v d : ℕ}
    (h : (x <<< 26) + (d <<< 28) ≤ (y <<< 26) + v*d + d) :
    2^26*((x:ℤ)-y) ≤ ((v:ℤ) - 2^28 + 1) * d :=
  have he : x * (2:ℤ)^26 + d*2^28 ≤ y*2^26 + v*(d:ℤ) + d := by
    simp only [Nat.shiftLeft_eq] at h
    exact_mod_cast h
  by linarith only [he]

theorem q_scale {x v d : ℕ} (h : v*d ≤ (x <<< 26)+(d <<< 28)) :
    ((v:ℤ) - 2^28) * d ≤ 2^26*(x:ℤ) :=
  have he : v*(d:ℤ) ≤ x*2^26 + d*2^28 := by
    simp only [Nat.shiftLeft_eq] at h
    exact_mod_cast h
  by linarith only [he]

variable {b : Box}

theorem cut_eq (hb : narrow b) (n : ℕ) : (left' b n : ℤ) = cut b n :=
  have hh := hb.1.trans hb.2.1
  have le : b.lo.toNat ≤ b.hi.toNat := Int.toNat_le_toNat hb.2.1
  by simp only [left', cut, hi, lo, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_sub le, Int.toNat_of_nonneg hb.1,Int.toNat_of_nonneg hh]

theorem cut_size (hb : narrow b) {n : ℕ} (hn : n ≤ 32) : left' b n ≤ 2^36 :=
  have hl := Nat.mul_le_mul_right (b.hi.toNat - b.lo.toNat) hn
  have ha := hb.1
  have he := hb.2.1
  have hu := hb.2.2
  by unfold left'; omega

theorem row_pass (hb : narrow b) (s : Segment) (j : J) (hs : test b s j = true) :
    testRow b s j = true :=
  let ⟨hx,hz⟩ := Bool.and_eq_true_iff.mp hs
  let ⟨hpos,hbase⟩ := Bool.and_eq_true_iff.mp hx
  have ha := cut_size hb (n := s.val) (by omega)
  have hc := cut_size hb (n := s.val+1) (by omega)
  have he : (dn (left' b s) (left' b (s.val+1)) j:ℤ) = den (left b s) (right b s) j :=
    (dn_eq ha hc j).trans (by rw [cut_eq hb,cut_eq hb]; rfl)
  have hn : (pos (left' b s) (left' b (s.val+1)) j 0:ℤ) = num (left b s) (right b s) 0 j :=
    (base_eq ha hc j).trans (by rw [cut_eq hb,cut_eq hb]; rfl)
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ((Int.natCast_pos.mpr (Nat.blt_eq.mp hpos)).trans_eq he),
      decide_eq_true (by rw [← he,← hn]; exact q_scale (Nat.ble_eq.mp hbase))⟩,
    (allBelow_iff _ _).mpr (fun i hi =>
      let ⟨hl,hu⟩ := Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp hz i hi)
      let k : Order := idx i
      have hi' : k.val = i := Nat.mod_eq_of_lt hi
      have hk : (pos (left' b s) (left' b (s.val+1)) j (i+1):ℤ) -
          neg (left' b s) (left' b (s.val+1)) j (i+1) = num (left b s) (right b s) (k.val+1) j :=
        by simpa only [hi', cut_eq hb, left, right] using num_eq ha hc j k
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true
        (by rw [← he,← hk]; exact scaled (Nat.ble_eq.mp hl)),
        decide_eq_true (by rw [← he,← hk]; exact right_scale (Nat.ble_eq.mp hu))⟩)⟩

theorem good (hb : narrow b) (hv : verify' b = true) : Good b :=
  ⟨(allBelow_iff _ 32).mpr fun s hs' =>
    (allBelow_iff _ 20).mpr fun j hj =>
      row_pass hb (idx s) (idx j)
        (by simpa only [idx,Nat.mod_eq_of_lt hs',Nat.mod_eq_of_lt hj] using
          (allBelow_iff _ _).mp ((allBelow_iff _ _).mp hv s hs') j hj)⟩

end T22.Price.Cal.Coeff
