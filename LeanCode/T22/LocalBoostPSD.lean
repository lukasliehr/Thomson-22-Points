import T22.LocalBoostBlock
import CAP.LocalMin.Sound

/-! Schur complement tested as a single 132 by 132 positive block.
There is no inversion operation in the certificate checker. -/
namespace T22.Boost
noncomputable section
open Matrix Finset

def Close {n : ℕ} (A G : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, |(A i j - if i = j then 1/32768 else 0) - G i j / 2^30| ≤ 1 / 2^23

private theorem rescale {x y : ℝ} (b : Prop) [Decidable b]
    (h : |(x - if b then 1/32768 else 0) - y / 2^30| ≤ 1 / 2^23) :
    (2^30*x - (y + (if b then 2^30*(1/32768) else 0)))^2 ≤ (128:ℝ)^2 :=
  have he : 2^30*x - (y + (if b then 2^30*(1/32768) else 0)) =
      2^30*((x - if b then 1/32768 else 0) - y / 2^30) := by split_ifs <;> ring
  have hl : |2^30*x - (y + (if b then 2^30*(1/32768) else 0))| ≤ 128 := by
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2^30)]
    linarith only [h]
  by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hl 2

theorem close_lower {n : ℕ} {A G : Matrix (Fin n) (Fin n) ℝ} (hn : n ≤ 132)
    (hg : G.PosDef) (hc : Close A G) (x : Fin n → ℝ) :
    1/100000 * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x :=
  have herr : ∑ i, ∑ j, (2^30*A i j - (G i j + (if i = j then 2^30*(1/32768) else 0)))^2 ≤
      ((2:ℝ)^30*(1/50000))^2 := calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (128:ℝ)^2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => rescale _ (hc i j)
    _ = (n:ℝ)*(n*128^2) := by simp
    _ ≤ 132*(132*128^2) := by gcongr <;> exact_mod_cast hn
    _ ≤ _ := by norm_num
  have hl := CAP.LocalMin.quad_lower_of_posDef G hg A (2^30) (1/32768) (1/50000)
    (by norm_num) (by norm_num) herr x
  have he : (1:ℝ)/100000 ≤ 1/32768 - 1/50000 := by norm_num
  by simpa only [dotProduct, mulVec, mul_sum, mul_assoc, sq] using!
      (mul_le_mul_of_nonneg_right he (sum_nonneg fun i _ => sq_nonneg (x i))).trans hl

def adjusted (b : Bool) (X : Config) : EMat :=
  H b X - (90*(21/1000)^2 - if b then 0 else 3/20 : ℝ) • (1 : EMat)

theorem adjusted_entry (b : Bool) (X : Config) (r c : Fin 66) :
    adjusted b X r c - (if r = c then 1/32768 else 0) =
      H b X r c - if r = c then shiftVal b else 0 :=
  if he : r = c then by simp [adjusted, shiftVal, he, sub_add_eq_sub_sub]
  else by simp [adjusted, he]

def embed : Fin 66 ⊕ Fin 66 ≃ Fin 132 := @finSumFinEquiv 66 66

def big (X : Config) : Matrix (Fin 132) (Fin 132) ℝ :=
  (fromBlocks (adjusted false X) (1 : EMat) (1 : EMat) M).submatrix embed.symm embed.symm

variable {X : Config}

theorem close_fine (h : Inside X) : Close (adjusted true X) G1 :=
  fun r c => by
    rw [adjusted_entry]
    exact entry_distance 66 rows1 (r := r) (c := c) (eValue true h r c)
      (all_sound fine_entries r c)

theorem upper_test (r c : Fin 66) :
    contain (value false r c) (target 132 rows0 r c) = true ∧
    contain (across r c) (target 132 rows0 r (c.val+66)) = true ∧
    contain (bottom r c) (target 132 rows0 (r.val+66) (c.val+66)) = true := by
  simpa only [coarseOk, Bool.and_eq_true, and_assoc] using all_sound coarse_entries r c

private theorem across_test (r c : Fin 66) :
    |(1 : EMat) r c - G0 (embed (.inl r)) (embed (.inr c)) / 2^30| ≤ 1/2^23 :=
  have he : E (across r c) ((1 : EMat) r c) :=
    if h : r = c then by simpa [across, kr, h, Matrix.one_apply] using e1
    else by simpa [across, kr, Nat.beq_eq, ← Fin.ext_iff, h, Matrix.one_apply] using e0
  have hf : (embed (.inr c)).val = c.val+66 := Nat.add_comm _ _
  entry_distance 132 rows0 (r := embed (.inl r)) (c := embed (.inr c)) he
    (by rw [hf]; exact (upper_test r c).2.1)

private theorem bottom_test (r c : Fin 66) :
    |(M r c - if r = c then 1/32768 else 0) -
      G0 (embed (.inr r)) (embed (.inr c)) / 2^30| ≤ 1/2^23 :=
  have he : E (kr r c margin) (if r = c then 1/32768 else 0) :=
    if h : r = c then by simpa [kr, h] using eMargin
    else by simpa [kr, Nat.beq_eq, ← Fin.ext_iff, h] using e0
  have hf : ∀ i, (embed (.inr i)).val = i.val+66 := fun i => Nat.add_comm _ _
  entry_distance 132 rows0 (r := embed (.inr r)) (c := embed (.inr c)) (eMinus (eM r c) he)
    (by rw [hf,hf]; exact (upper_test r c).2.2)

theorem close_big (h : Inside X) : Close (big X) G0 := by
  intro i j
  obtain ⟨r,rfl⟩ := embed.surjective i
  obtain ⟨c,rfl⟩ := embed.surjective j
  simp only [big, Matrix.submatrix_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
  cases r with
  | inl r =>
    cases c with
    | inl c =>
      simp only [fromBlocks_apply₁₁, Sum.inl.injEq, adjusted_entry]
      exact entry_distance 132 rows0 (r := embed (.inl r)) (c := embed (.inl c))
        (eValue false h r c) (upper_test r c).1
    | inr c => simpa using across_test r c
  | inr r =>
    cases c with
    | inl c =>
      have hs : G0 (embed (.inl c)) (embed (.inr r)) = G0 (embed (.inr r)) (embed (.inl c)) :=
        congrArg (Int.cast : ℤ → ℝ) (CAP.PSD.gram_symm params0 rows0 _ _)
      simpa [hs, Matrix.one_apply, eq_comm (a := r) (b := c)] using across_test c r
    | inr c => simpa using bottom_test r c

theorem fine_lower (h : Inside X) (x : EVec) :
    1/100000 * (x ⬝ᵥ x) ≤ x ⬝ᵥ adjusted true X *ᵥ x :=
  close_lower (by decide) G1_pos (close_fine h) x

theorem big_nonneg (h : Inside X) (x : Fin 132 → ℝ) : 0 ≤ x ⬝ᵥ big X *ᵥ x :=
  (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/100000) (show 0 ≤ x ⬝ᵥ x from sum_nonneg fun i _ => mul_self_nonneg _)).trans
    (close_lower (by decide) G0_pos (close_big h) x)

end
end T22.Boost
