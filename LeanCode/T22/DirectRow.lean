import T22.DirectGather

/-! Central convolution over the twenty-one signed factors of all 22 rows. -/
noncomputable section
namespace T22.Rank.Direct.Row
open CAP CAP.PSD Finset
set_option exponentiation.threshold 20000

def stride := 756
def headMask := Nat.mul (mask w) (ones stride 22)
def grasp (x : ℕ) := Nat.land (Nat.shiftRight x 720) headMask

theorem stride_pos : 0 < stride := by decide
theorem narrow : w ≤ stride := by decide
theorem mask_lt : mask w < 2^stride :=
  (show mask w < 2^w by rw [mask_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos).trans_le
    (Nat.pow_le_pow_right (by decide) narrow)

theorem mask_rep : headMask = packSum stride 22 (fun _ => mask w) := by
  rw [headMask, Nat.mul_eq, ones_eq _ _ stride_pos, ← packSum_const]

theorem head_lt : headMask < 2^(stride*22) :=
  mask_rep.trans_lt (packSum_lt _ _ _ (fun _ _ => mask_lt))

theorem slot_and (a b j : ℕ) :
    slot stride (a &&& b) j = slot stride a j &&& slot stride b j := by
  rw [slot_eq, Nat.and_div_two_pow, Nat.and_mod_two_pow, slot_eq, slot_eq]

theorem slot_head (j : ℕ) (hj : j < 22) : slot stride headMask j = mask w := by
  rw [mask_rep, slot_packSum _ _ _ (fun _ _ => mask_lt) _ hj]

theorem slot_low (x j : ℕ) :
    slot stride (x >>> 720) j &&& mask w = slot w x (21*j+20) := by
  rw [slot_eq, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _
    (pow_dvd_pow (2 : ℕ) narrow), slot_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
    ← pow_add]
  rw [show 720 + stride*j = w*(21*j+20) by unfold stride w; ring]

theorem grasp_eq (x : ℕ) :
    grasp x = packSum stride 22 (fun j => slot w x (21*j+20)) :=
  have ht : grasp x < 2^(stride*22) := Nat.and_le_right.trans_lt head_lt
  (packSum_slot stride 22 (grasp x) ht).symm.trans
    (packSum_congr stride 22 fun j hj => by
      change slot stride ((x >>> 720) &&& headMask) j = _
      rw [slot_and, slot_head j hj, slot_low])


theorem row_slot (x i j : ℕ) (hj : j < 21) :
    slot w (u x i) j = slot w x (21*i+j) := by
  change slot w ((x >>> (756*i)) &&& mask 756) j = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  exact (slot_mod w (x / 2^(756*i)) 21 j hj).trans
    (by rw [show 756*i = w*(21*i) by unfold w; ring, slot_div])

theorem narrow_digit {x : ℕ} (h : valid x = true) (i : ℕ) (hi : i < 462) :
    slot w x i < 2^15 := by
  have hv : slot w (u x (i/21)) (i%21) = slot w x i := by
    rw [row_slot _ _ _ (by omega),Nat.div_add_mod]
  exact hv ▸ (row_ok h (i := i/21) (by omega)).lt (i%21) (by omega)

private theorem center_raw (f g : ℕ → ℕ)
    (hf : ∀ i < 21, f i < 2^15) (hg : ∀ j < 462, g j < 2^15)
    (j : ℕ) (hj : j < 22) :
    slot w (packSum w 21 f * packSum w 462 g) (21*j+20) =
      ∑ i ∈ range 21, f i * g (21*j+20-i) := by
  have hc : ∀ i k, i < 21 → k < 462 → f i * g k < 2^30 :=
    fun i k hi hk =>
      (Nat.mul_lt_mul'' (hf i hi) (hg k hk)).trans_eq (by decide)
  have hv (k : ℕ) (_ : k < 21+462-1) : convAt 21 462 f g k < 2^w :=
    (convAt_lt 21 462 f g _ (by decide) (by decide) hc k).trans_le (by decide)
  rw [packSum_mul_packSum w 21 462 f g (by decide) (by decide),
    slot_packSum _ _ _ hv _ (by omega), convAt, ← Finset.sum_range_add_sum_Ico _ (show 21 ≤ 21*j+20+1 by omega)]
  rw [sum_eq_zero (s := Ico 21 (21*j+20+1)) (fun k hk => by
    rw [if_neg (not_lt.mpr (mem_Ico.mp hk).1), zero_mul]), add_zero]
  exact sum_congr rfl fun k hk => by rw [if_pos (mem_range.mp hk), if_pos (by omega)]


theorem all_rows {b : ℕ} (hb : valid b = true) (hb' : b < 2^(w*462))
    {x : ℕ} (hx : Good 21 x) :
    grasp (b * revP w x 21) = packSum stride 22
      (fun j => dotP w 21 (u b j) (revP w x 21)) := by
  have hl (i : ℕ) (_ : i < 21) : slot w x (21-1-i) < 2^15 := hx.lt _ (by omega)
  rw [mul_comm,grasp_eq]
  refine packSum_congr _ _ fun j hj => ?_
  have he : ∀ i : ℕ, i < 21 → 21*j+20-i = 21*j + (21-1-i) := by intros; omega
  have hk := center_raw _ (slot w b) hl (narrow_digit hb) j hj
  rw [packSum_slot _ _ b hb'] at hk
  have cr := row_ok hb hj
  rw [dotP_eq w 21 15 5 _ _ (by decide) (by decide) (by decide) cr.1 cr.lt hx.lt,
      ← sum_range_reflect (fun i => slot w (u b j) i * slot w x i) 21,
      revP_eq, hk]
  exact sum_congr rfl fun k hk => by
    rw [he k (mem_range.mp hk),row_slot b j _ (by omega),mul_comm]

end T22.Rank.Direct.Row
