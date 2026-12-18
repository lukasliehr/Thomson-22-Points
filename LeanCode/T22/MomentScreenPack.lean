import T22.MomentScreenCode

/-! Bit-parallel classification primitives, parameterized by the input
stride. A modular fold packs a column of Boolean digits into consecutive
bits when the stride is larger than the height of the packet by two. -/
noncomputable section
namespace T22.Split.Filter18
open Finset CAP

theorem sum_eq (f : ℕ → ℕ) : ∀ n, listSum f n = ∑ i ∈ range n, f i
  | 0 => (sum_range_zero f).symm
  | n+1 => (congrArg (· + f n) (sum_eq f n)).trans (sum_range_succ _ _).symm

theorem sum_univ (f : ℕ → ℕ) (m : ℕ) :
    listSum f m = ∑ i : Fin m, f i.val :=
  (sum_eq f m).trans (Fin.sum_univ_eq_sum_range f m).symm

theorem bit_value (q : ℕ) : q &&& 1 = (q.testBit 0).toNat := by
  rw [Nat.and_comm,Nat.one_and_eq_mod_two,Nat.testBit_zero]
  have h := Nat.mod_lt q (show 0<2 by decide)
  rcases (show q % 2 = 0 ∨ q % 2 = 1 by omega) with h|h <;> simp [h]

theorem slot_test {w p : ℕ} (q j : ℕ) (hp : p < w) :
    (slot w q j).testBit p = q.testBit (w*j+p) := by
  rw [slot_eq,Nat.testBit_mod_two_pow,decide_eq_true hp,Bool.true_and,
    ←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

theorem plane_eq {w p : ℕ} (m q : ℕ) (hp : p < w) :
    (q >>> p) &&& ones w m = packSum w m (fun j => ((slot w q j).testBit p).toNat) := by
  have hw := Nat.zero_lt_of_lt hp
  have h₀ : 1 < 2^w := (Nat.one_lt_two_pow_iff.mpr hw.ne')
  have hb : ones w m < 2^(w*m) := by
    rw [ones_eq w m hw]
    exact packSum_lt _ _ _ fun _ _ => h₀
  let z := q >>> p
  have hz := Nat.mod_lt z (Nat.two_pow_pos (w*m))
  have e : z &&& ones w m = z % 2^(w*m) &&& ones w m := by
    have a : z &&& ones w m < 2^(w*m) := lt_of_le_of_lt Nat.and_le_right hb
    simpa only [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt hb] using
      (Nat.and_mod_two_pow (a:=z) (b:=ones w m) (n:=w*m))
  rw [e,←packSum_slot w m _ hz,ones_eq w m hw,
    packSum_and w m _ _ (fun i _ => slot_lt _ _ i) (fun _ _ => h₀)]
  apply packSum_congr
  intro j hj
  rw [slot_mod _ _ _ _ hj,bit_value,slot_test _ _ hw,Nat.add_zero,slot_test _ _ hp]
  simp only [z,Nat.testBit_shiftRight,Nat.add_comm p]

theorem ge_eq {w a : ℕ} (m : ℕ) {f : ℕ → ℕ} (hw : 6 < w) (ha : a ≤ 64)
    (hl : ∀ j < m, f j < 64) :
    (packSum w m f + (64-a)*ones w m) >>> 6 &&& ones w m =
    packSum w m (fun j => if a ≤ f j then 1 else 0) := by
  have hb : 128 ≤ 2^w := Nat.pow_le_pow_right (show (0:ℕ)<2 by decide) (show 7 ≤ w by omega)
  rw [plane_eq _ _ hw,ones_eq w m (by omega),←packSum_add_const]
  apply packSum_congr
  intro j hj
  rw [slot_packSum _ _ _ (fun k hk => by have := hl k hk; omega) _ hj,
    Nat.testBit_eq_decide_div_mod_eq]
  have := hl j hj
  split <;> simp [show (2:ℕ)^6 = 64 by decide] <;> omega

theorem fold_mod (w m : ℕ) (f : ℕ → ℕ) :
    packSum (w+1) m f ≡ packSum 1 m f [MOD 2^w-1] := by
  have he : (2:ℕ)^w ≡ 1 [MOD 2^w-1] := by
    have e : (2:ℕ)^w - 1 + 1 = 2^w := Nat.sub_add_cancel Nat.one_le_two_pow
    calc 2^w % (2^w-1) = (2^w-1+1) % (2^w-1) := by rw [e]
         _ = 1 % (2^w-1) := Nat.add_mod_left _ _
  have ht : (2:ℕ)^(w+1) ≡ 2^1 [MOD 2^w-1] := by
    rw [pow_succ,pow_one]
    simpa only [one_mul] using he.mul_right 2
  unfold packSum
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,pow_mul,pow_mul]
    exact ih.add ((ht.pow m).mul_left _)

theorem compact_eq {w m : ℕ} {f : ℕ → ℕ} (h : m < w)
    (hf : ∀ j < m, f j ≤ 1) :
    packSum (w+1) m f % (2^w-1) = packSum 1 m f := by
  have hh : packSum 1 m f < 2^m :=
    by simpa using packSum_lt 1 m f (fun i hi => by have := hf i hi; omega)
  have e : 2^m < 2^w := Nat.pow_lt_pow_right (by decide) h
  exact (show _ = _ from fold_mod w m f).trans (Nat.mod_eq_of_lt (by omega))

end T22.Split.Filter18
