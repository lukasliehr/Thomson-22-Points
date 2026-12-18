import T22.DirectCover

/-! A lower bound for the contribution of each interval and the sum of
all entries. The scale is 2^38 and the offset is charged for all 231 pairs. -/
noncomputable section
namespace T22.Rank.Direct
open CAP Finset Fast

variable {r : Ticket} {Y : Config}

theorem hint_eq (r : Ticket) (i j : Label) :
    price r i j = Bank.bid (value r.factor i j) (slot 144
      (Bank.select (pairType r.graph i j)) (slot 10 r.hint (addr i j))) :=
  have hf (x y : ℕ) (f : ℕ → ℕ → ℕ) :
      (frcN x fun t => frcN y fun s => frcN (f t s) (Bank.bid s)) = Bank.bid y (f x y) := rfl
  have h1 : Labels.vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have h2 : Labels.vertex j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  by rw [price,h1,h2]; exact hf _ _ (fun t _ => slot 144 (Bank.select t) (slot 10 r.hint (addr i j)))

theorem supports_ticket (hc : Envelope) (hf : valid r.factor = true) (hy : admissible Y)
    (hm : Mesh Y r.graph) :
    supports Y (Z r.factor) (scaled 250 r.graph Y) (charged r) :=
  fun i j hij =>
    have hz : Z r.factor i j = ((value r.factor i j : ℝ) - Bin.biasZ) / 2^24 := by
      rw [z_digit, ← slopes_eq hf, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,unit]
      ring
    have ht := hc (kind r.graph i j) (kind_valid hm.toValidCounts hij) _
      (kind_contains hy hm hij) _ (value_lt hf i j) _ (slot_lt 10 r.hint (addr i j))
    by simpa only [charged,hint_eq,kind_key,hz,gram_apply,amount_pair,scaled,Nat.cast_ofNat] using! ht
private theorem const_pairs (z : ℝ) : pairs (fun _ _ => z) = 231*z :=
  have h := split_sum (fun _ _ => z) (fun _ _ => rfl)
  by norm_num [Label] at h; linarith only [h]

theorem price_nat (r : Ticket) :
    (prices r : ℝ) = pairs (fun i j => (price r i j:ℝ)) := by
  simp only [prices, addUp_eq, pairs, Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [if_pos h, Nat.blt_eq.mpr (show i.val < j.val from h)]
  · rw [if_neg h,show Nat.blt i.val j.val = false from
       Bool.eq_false_iff.mpr (fun e => h (Nat.blt_eq.mp e))]
    exact Nat.cast_zero

theorem charge_total (r : Ticket) :
    pairs (charged r) = ((prices r:ℝ) - 231*Bank.offset) / 2^38 := by
  rw [price_nat, ←const_pairs]
  simp only [charged, pairs, ←sum_sub_distrib, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simp [h] else by simp [h]

theorem diagonal_total {x : ℕ} (hx : valid x = true) :
    Matrix.trace (Z x) = ((diagonal x:ℝ)-22*Bin.biasZ) / 2^24 :=
  have h (i : Label) :
      Z x i i = ((value x i i:ℝ) - Bin.biasZ) / 2^24 := by
    rw [z_digit,← slopes_eq hx i i,Int.cast_sub, Int.cast_natCast,Int.cast_natCast,unit]
    ring
  by
    simp only [Matrix.trace, Matrix.diag_apply, h, diagonal, addUp_eq, Nat.cast_sum, ← sum_div,
       sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Label, Fintype.card_fin, Nat.cast_ofNat]

end T22.Rank.Direct

