import T22.LocalStrongFastPair

namespace T22.Packed.Fast

open CAP T22.Packed

noncomputable section

theorem slice_fast (A start count : ℕ) :
    Nat.land (Nat.shiftRight A (64 * start)) (mask (64 * count)) =
      slice A start count := by
  change (A >>> (64 * start)) &&& mask (64 * count) = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, slice]

theorem slot_slice (A start count hint : ℕ) (hh : hint < count) :
    slot 64 (slice A start count) hint = slot 64 A (hint + start) := by
  rw [slice, slot_mod 64 _ count hint hh, slot_div, add_comm]

def priceOffset : ℤ := 2^62 + 2^34

theorem block_sound {m A lo hi hint neg : ℕ} (hne : neg ≤ 2^34)
    (h : block m A lo hi hint neg < bad) :
    lo < hi ∧ hi ≤ m ∧ rowOK (m*16) (lo*16) ((hi-lo)*16) hint (A:ℤ) = true ∧
    (block m A lo hi hint neg : ℤ) - priceOffset =
      lower (A:ℤ) (lo*16) hint - neg := by
  simp only [block, force, slice_fast, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h ⊢
  split_ifs with hit
  · exact
      let ⟨⟨⟨⟨hlo,hhi⟩,hh⟩,hx⟩,hm⟩ := hit
      let ho : rowOK (m*16) (lo * 16) ((hi - lo) * 16) hint ↑A = true := by
        simp only [rowOK, minOK, Bool.and_eq_true, decide_eq_true_eq,
          Int.toNat_natCast, slot_slice _ _ _ _ hh, beq_iff_eq]
        exact ⟨by omega, ⟨hh, hx⟩, hm⟩
      ⟨hlo, hhi, ho, by
        simp only [priceOffset, lower, Int.toNat_natCast]
        omega⟩
  · exact (lt_irrefl bad (by simpa only [if_neg hit] using h)).elim

theorem forced_test (s : ℕ) (p : ℕ → Bool) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) :
    (frcN s fun neg => if p neg then frcN (f neg) (g neg) else bad) =
      if p s then g s (f s) else bad := by
  simp only [force]

theorem contribution_eq (m : ℕ) (cols : ℕ → ℕ) (a b c d e f g lo hi hint : ℕ) :
    contribution m cols a b c d e f g lo hi hint =
    if (s7 a b c d e f g) + 2*(negatives a b c d e f g) < 256624295936 then
      block m (combine m cols a b c d e f g) lo hi hint (negatives a b c d e f g) else bad :=
  let he := forced_test (negatives a b c d e f g)
    (fun x => Nat.blt (Nat.add (s7 a b c d e f g) (Nat.mul 2 x)) 256624295936)
    (fun _ => combine m cols a b c d e f g) (fun x A => block m A lo hi hint x)
  he.trans (if_congr (Iff.of_eq Nat.blt_eq) rfl rfl)

theorem contribution_sound {m : ℕ} {cols : ℕ → ℕ} {a b c d e f g lo hi hint : ℕ}
    (h : contribution m cols a b c d e f g lo hi hint < bad)
    (hp : ∑ k, |weight a b c d e f g k| < 2^34 → 0 ≤ fieldSum m cols (weight a b c d e f g)) :
    let w := weight a b c d e f g
    let z := fieldSum m cols w
    lo < hi ∧ hi ≤ m ∧ ∑ k, |w k| < 2^34 ∧
    rowOK (m*16) (lo*16) ((hi-lo)*16) hint z = true ∧
    (contribution m cols a b c d e f g lo hi hint : ℤ) - priceOffset =
      lower z (lo*16) hint + loss w := by
  rw [contribution_eq] at h ⊢
  split_ifs at h ⊢ with ht
  · exact
      let hab := budget ht
      let z := block_sound hab.2 h
      let hc := combine_eq m cols a b c d e f g (hp hab.1)
      ⟨z.1, z.2.1, hab.1, by rw [← hc]; exact z.2.2.1, by
        rw [← hc, loss_eq, ← sub_eq_add_neg]
        exact z.2.2.2⟩
  · exact (lt_irrefl bad h).elim

end
end T22.Packed.Fast
