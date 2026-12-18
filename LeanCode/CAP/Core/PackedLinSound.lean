module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import CAP.Core.PackedLemmas
public import CAP.Core.PackedLin

/-!
# E1 for polynomials in two variables with sparse factors: soundness

`linB_sound`: if `linB W S n items` accepts, then for all elements `s`, `u` of a commutative ring

  `∑ a, T_a(s, u) * N_a(s, u) = 0`,

where `T_a(s, u) = spEv (chi S s u) T_a` is the sparse polynomial of the item `a` and
`N_a(s, u) = polyEv W S s u (P, M, np)` the polynomial of its pair of packed numbers; the monomial at the position
`i` is `chi S s u i = s ^ (i / S) * u ^ (i % S)`.

The proof. `spFam l f` is the family of the coefficients of the product of a sparse polynomial `l` and a polynomial
with the coefficients `f`, and `linFam` the sum over the items. The value of the test is `∑ i, linFam i * 2^(W i)`
(`linFam_val`); the family is below `2^W` in absolute value (`linFam_bound`), so it vanishes (`digits_zero`); and
the sum of `linFam i * chi i` is the left-hand side of the claim (`linFam_ev`), because no shift moves a nonzero
coefficient out of its row.

`slot_mul_sp`: the slots of the product of a packed number and a sparse polynomial with natural coefficients.
`digSum_eq`: the sum of the slots is the remainder modulo `2^W - 1`.
-/

@[expose] public section

namespace CAP

open Finset

theorem frcN_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := rfl

/-- The integer of a pair. -/
def toZ (a : ℕ × ℕ) : ℤ := (a.1 : ℤ) - a.2

theorem monus_cast (a b : ℕ) : ((a - b : ℕ) : ℤ) - ((b - a : ℕ) : ℤ) = (a : ℤ) - b := by omega

/-! ## Sparse polynomials -/

/-- The value `∑ (cp - cn) * φ t` of a sparse polynomial, for a function `φ` on the positions. -/
def spEv {R : Type*} [CommRing R] (φ : ℕ → R) (l : List (ℕ × ℕ × ℕ)) : R :=
  (l.map fun x => ((x.2.1 : R) - (x.2.2 : R)) * φ x.1).sum

theorem spEv_nil {R : Type*} [CommRing R] (φ : ℕ → R) : spEv φ [] = 0 := rfl

theorem spEv_cons {R : Type*} [CommRing R] (φ : ℕ → R) (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    spEv φ (x :: l) = ((x.2.1 : R) - (x.2.2 : R)) * φ x.1 + spEv φ l := by
  simp [spEv]

theorem spEv_append {R : Type*} [CommRing R] (φ : ℕ → R) (a b : List (ℕ × ℕ × ℕ)) :
    spEv φ (a ++ b) = spEv φ a + spEv φ b := by
  simp [spEv]

theorem spNum_cons (W : ℕ) (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) :
    spNum W (x :: l)
      = ((spNum W l).1 + x.2.1 * 2 ^ (W * x.1), (spNum W l).2 + x.2.2 * 2 ^ (W * x.1)) := by
  show ((spNum W l).1 + x.2.1 <<< (W * x.1), (spNum W l).2 + x.2.2 <<< (W * x.1)) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]

theorem toZ_spNum (W : ℕ) : ∀ l : List (ℕ × ℕ × ℕ),
    toZ (spNum W l) = spEv (fun t => (2 : ℤ) ^ (W * t)) l := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [spNum_cons, spEv_cons, ← ih]
    simp only [toZ]
    push_cast
    ring

theorem spL1_cons (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) : spL1 (x :: l) = x.2.1 + x.2.2 + spL1 l := rfl

/-! ## A shift of a family -/

/-- The sum of a shifted family against a function that is multiplicative where the family does not vanish. -/
theorem sum_shift {R : Type*} [CommRing R] (f : ℕ → ℤ) (φ : ℕ → R) (ψ : R) (c : ℤ) (t na n : ℕ)
    (hsupp : ∀ k, na ≤ k → f k = 0) (ht : t + na ≤ n)
    (hφ : ∀ k, k < na → f k ≠ 0 → φ (t + k) = ψ * φ k) :
    ∑ i ∈ range n, (((if t ≤ i then c * f (i - t) else 0 : ℤ)) : R) * φ i
      = (c : R) * ψ * ∑ k ∈ range na, (f k : R) * φ k := by
  have hn : n = t + (n - t) := by omega
  have h1 : ∑ i ∈ range n, (((if t ≤ i then c * f (i - t) else 0 : ℤ)) : R) * φ i
      = ∑ k ∈ range (n - t), ((c * f k : ℤ) : R) * φ (t + k) := by
    conv_lhs => rw [hn]
    rw [sum_range_add]
    have h0 : ∑ i ∈ range t, (((if t ≤ i then c * f (i - t) else 0 : ℤ)) : R) * φ i = 0 :=
      sum_eq_zero fun i hi => by
        have := mem_range.mp hi
        rw [if_neg (by omega), Int.cast_zero, zero_mul]
    rw [h0, zero_add]
    refine sum_congr rfl fun k _ => ?_
    rw [if_pos (Nat.le_add_right t k), Nat.add_sub_cancel_left]
  have h2 : ∑ k ∈ range (n - t), ((c * f k : ℤ) : R) * φ (t + k)
      = ∑ k ∈ range na, ((c * f k : ℤ) : R) * φ (t + k) := by
    symm
    refine sum_subset (fun k hk => mem_range.mpr (by have := mem_range.mp hk; omega)) fun k _ hk => ?_
    have hk' : na ≤ k := by
      by_contra h
      exact hk (mem_range.mpr (by omega))
    rw [hsupp k hk', mul_zero, Int.cast_zero, zero_mul]
  rw [h1, h2, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  by_cases h : f k = 0
  · rw [h, mul_zero, Int.cast_zero, zero_mul, zero_mul, mul_zero]
  · rw [hφ k (mem_range.mp hk) h]
    push_cast
    ring

/-- The coefficient at the position `i` of the product of the sparse polynomial `l` and the polynomial with the
coefficients `f`. -/
def spFam (l : List (ℕ × ℕ × ℕ)) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  (l.map fun x => if x.1 ≤ i then ((x.2.1 : ℤ) - x.2.2) * f (i - x.1) else 0).sum

theorem spFam_nil (f : ℕ → ℤ) (i : ℕ) : spFam [] f i = 0 := rfl

theorem spFam_cons (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (f : ℕ → ℤ) (i : ℕ) :
    spFam (x :: l) f i = (if x.1 ≤ i then ((x.2.1 : ℤ) - x.2.2) * f (i - x.1) else 0) + spFam l f i := by
  simp [spFam]

/-- The sum of the family of a product against a function `φ` on the positions. -/
theorem spFam_ev {R : Type*} [CommRing R] (φ ψ : ℕ → R) (f : ℕ → ℤ) (na n : ℕ)
    (hsupp : ∀ k, na ≤ k → f k = 0) : ∀ l : List (ℕ × ℕ × ℕ),
    (∀ x ∈ l, x.1 + na ≤ n ∧ ∀ k, k < na → f k ≠ 0 → φ (x.1 + k) = ψ x.1 * φ k) →
    ∑ i ∈ range n, (spFam l f i : R) * φ i = spEv ψ l * ∑ k ∈ range na, (f k : R) * φ k := by
  intro l
  induction l with
  | nil =>
    intro _
    simp [spFam_nil, spEv_nil]
  | cons x l ih =>
    intro h
    have hx := h x (List.mem_cons_self ..)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e : ∀ i, (spFam (x :: l) f i : R) * φ i
        = (((if x.1 ≤ i then ((x.2.1 : ℤ) - x.2.2) * f (i - x.1) else 0 : ℤ)) : R) * φ i + (spFam l f i : R) * φ i := by
      intro i
      rw [spFam_cons, Int.cast_add, add_mul]
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, hl,
      sum_shift f φ (ψ x.1) ((x.2.1 : ℤ) - x.2.2) x.1 na n hsupp hx.1 hx.2, spEv_cons]
    push_cast
    ring

/-- The family of a product is bounded by the sum of the absolute values of the sparse factor times a bound for
the other factor. -/
theorem spFam_abs_le (f : ℕ → ℤ) (K : ℤ) (hK : ∀ k, |f k| ≤ K) (i : ℕ) : ∀ l : List (ℕ × ℕ × ℕ),
    |spFam l f i| ≤ (spL1 l : ℤ) * K := by
  have hK0 : 0 ≤ K := (abs_nonneg (f 0)).trans (hK 0)
  intro l
  induction l with
  | nil => simp [spFam_nil, spL1]
  | cons x l ih =>
    rw [spFam_cons, spL1_cons]
    have h1 : |(if x.1 ≤ i then ((x.2.1 : ℤ) - x.2.2) * f (i - x.1) else 0)| ≤ ((x.2.1 : ℤ) + x.2.2) * K := by
      by_cases h : x.1 ≤ i
      · rw [if_pos h, abs_mul]
        have h2 : |((x.2.1 : ℤ) - x.2.2)| ≤ (x.2.1 : ℤ) + x.2.2 := by
          rw [abs_le]
          constructor <;> omega
        exact mul_le_mul h2 (hK _) (abs_nonneg _) (by omega)
      · rw [if_neg h, abs_zero]
        exact mul_nonneg (by omega) hK0
    have h3 := abs_add_le (if x.1 ≤ i then ((x.2.1 : ℤ) - x.2.2) * f (i - x.1) else 0) (spFam l f i)
    push_cast
    nlinarith

/-! ## The digits of zero -/

/-- A sum `∑ i < n, L i * B ^ i` with `|L i| < B` vanishes only if every `L i` vanishes. -/
theorem digits_zero (B : ℤ) (hB : 1 < B) : ∀ (n : ℕ) (L : ℕ → ℤ), (∀ i, i < n → |L i| < B) →
    ∑ i ∈ range n, L i * B ^ i = 0 → ∀ i, i < n → L i = 0
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, L, hb, hs, i, hi => by
    rw [sum_range_succ', pow_zero, mul_one] at hs
    have e : ∑ k ∈ range n, L (k + 1) * B ^ (k + 1) = B * ∑ k ∈ range n, L (k + 1) * B ^ k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e] at hs
    have h0 : L 0 = 0 := by
      by_contra hne
      have hq : L 0 = B * (-∑ k ∈ range n, L (k + 1) * B ^ k) := by linarith
      have hq0 : (-∑ k ∈ range n, L (k + 1) * B ^ k) ≠ 0 := by
        intro h
        rw [h, mul_zero] at hq
        exact hne hq
      have h1 := hb 0 (Nat.succ_pos n)
      rw [hq, abs_mul, abs_of_pos (by omega : (0 : ℤ) < B)] at h1
      have h2 : 1 ≤ |(-∑ k ∈ range n, L (k + 1) * B ^ k)| := Int.one_le_abs hq0
      nlinarith
    have hs' : ∑ k ∈ range n, L (k + 1) * B ^ k = 0 := by
      rw [h0, add_zero] at hs
      rcases mul_eq_zero.mp hs with h | h
      · omega
      · exact h
    cases i with
    | zero => exact h0
    | succ j =>
      exact digits_zero B hB n (fun k => L (k + 1)) (fun k hk => hb (k + 1) (Nat.succ_lt_succ hk)) hs' j
        (Nat.lt_of_succ_lt_succ hi)

/-! ## The slots of a pair of packed numbers -/

/-- The coefficient at the position `i` of the polynomial of the pair `(P, M)`. -/
def digZ (W P M i : ℕ) : ℤ := (slot W P i : ℤ) - slot W M i

theorem slot_eq_zero_of_lt (W x n i : ℕ) (hx : x < 2 ^ (W * n)) (hi : n ≤ i) : slot W x i = 0 := by
  rw [slot_eq]
  have h : x < 2 ^ (W * i) := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left W hi))
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]

/-- What `slotsOk` tests. -/
theorem slotsOk_sound {w n k c : ℕ} (hw : 0 < w) (h : slotsOk w n k c = true) :
    c < 2 ^ (w * n) ∧ ∀ j, slot w c j < 2 ^ k := by
  have h' : (Nat.blt c (1 <<< (w * n)) && Nat.beq (c &&& ((1 <<< w - 1 <<< k) * ones w n)) 0) = true := h
  rw [Bool.and_eq_true] at h'
  obtain ⟨h1, h2⟩ := h'
  have hc : c < 2 ^ (w * n) := by
    have := Nat.blt_eq.mp h1
    rwa [Nat.one_shiftLeft] at this
  refine ⟨hc, fun j => ?_⟩
  by_cases hj : j < n
  · by_cases hk : k ≤ w
    · have h3 : c &&& ((2 ^ w - 2 ^ k) * packSum w n (fun _ => 1)) = 0 := by
        have := Nat.eq_of_beq_eq_true h2
        rwa [Nat.one_shiftLeft, Nat.one_shiftLeft, ones_eq w n hw] at this
      have h4 := packSum_slot w n c hc
      rw [← h4] at h3
      exact slots_lt_of_and_hi w k n (slot w c) hk (fun j _ => slot_lt w c j) h3 j hj
    · exact lt_of_lt_of_le (slot_lt w c j) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [slot_eq_zero_of_lt w c n j hc (by omega)]
    exact Nat.two_pow_pos k

/-- The slot `b` of the row `a`. -/
theorem slot_row (W S x a b : ℕ) (hb : b < S) : slot W (slot (W * S) x a) b = slot W x (a * S + b) := by
  rw [slot_eq (W * S) x a, slot_mod W _ S b hb]
  have e : W * S * a = W * (S * a) := Nat.mul_assoc W S a
  rw [e, slot_div, Nat.mul_comm S a]

/-- If every row is below `2 ^ (W * Sa)`, the slots of a row from `Sa` on vanish. -/
theorem slot_pad (W S Sa x : ℕ) (hS : 0 < S) (h : ∀ a, slot (W * S) x a < 2 ^ (W * Sa)) (i : ℕ)
    (hi : Sa ≤ i % S) : slot W x i = 0 := by
  have e : i = i / S * S + i % S := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod i S).symm
  rw [e, ← slot_row W S x (i / S) (i % S) (Nat.mod_lt i hS)]
  exact slot_eq_zero_of_lt W _ Sa (i % S) (h (i / S)) hi

/-! ## The items -/

/-- An item `(T, P, M, np, Sa, k)`. -/
abbrev Item := List (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ

/-- What `itemOk` tests. -/
structure ItemFacts (W S n : ℕ) (it : Item) : Prop where
  ltP : it.2.1 < 2 ^ (W * (it.2.2.2.1 * S))
  ltM : it.2.2.1 < 2 ^ (W * (it.2.2.2.1 * S))
  digP : ∀ i, slot W it.2.1 i < 2 ^ it.2.2.2.2.2
  digM : ∀ i, slot W it.2.2.1 i < 2 ^ it.2.2.2.2.2
  padP : ∀ i, it.2.2.2.2.1 ≤ i % S → slot W it.2.1 i = 0
  padM : ∀ i, it.2.2.2.2.1 ≤ i % S → slot W it.2.2.1 i = 0
  terms : ∀ x ∈ it.1, x.1 + it.2.2.2.1 * S ≤ n ∧ x.1 % S + it.2.2.2.2.1 ≤ S

theorem termsOk_sound {S na Sa n : ℕ} : ∀ {l : List (ℕ × ℕ × ℕ)}, termsOk S na Sa n l = true →
    ∀ x ∈ l, x.1 + na ≤ n ∧ x.1 % S + Sa ≤ S := by
  intro l
  induction l with
  | nil => intro _ x hx; cases hx
  | cons y l ih =>
    intro h x hx
    have h' : (Nat.ble (y.1 + na) n && Nat.ble (y.1 % S + Sa) S && termsOk S na Sa n l) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨Nat.le_of_ble_eq_true h'.1.1, Nat.le_of_ble_eq_true h'.1.2⟩
    · exact ih h'.2 x hx

theorem itemOk_sound {W S n : ℕ} {it : Item} (hW : 0 < W) (hS : 0 < S) (h : itemOk W S n it = true) :
    ItemFacts W S n it := by
  have h' : (slotsOk W (it.2.2.2.1 * S) it.2.2.2.2.2 it.2.1 && slotsOk W (it.2.2.2.1 * S) it.2.2.2.2.2 it.2.2.1 &&
      slotsOk (W * S) it.2.2.2.1 (W * it.2.2.2.2.1) it.2.1 &&
      slotsOk (W * S) it.2.2.2.1 (W * it.2.2.2.2.1) it.2.2.1 &&
      Nat.ble it.2.2.2.2.1 S && termsOk S (it.2.2.2.1 * S) it.2.2.2.2.1 n it.1) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩, h6⟩ := h'
  have hWS : 0 < W * S := Nat.mul_pos hW hS
  have a1 := slotsOk_sound hW h1
  have a2 := slotsOk_sound hW h2
  have a3 := slotsOk_sound hWS h3
  have a4 := slotsOk_sound hWS h4
  exact ⟨a1.1, a2.1, a1.2, a2.2, slot_pad W S _ _ hS a3.2, slot_pad W S _ _ hS a4.2, termsOk_sound h6⟩

theorem itemsOk_sound {W S n : ℕ} (hW : 0 < W) (hS : 0 < S) : ∀ {items : List Item},
    itemsOk W S n items = true → ∀ it ∈ items, ItemFacts W S n it := by
  intro items
  induction items with
  | nil => intro _ it hit; cases hit
  | cons a items ih =>
    intro h it hit
    have h' : (itemOk W S n a && itemsOk W S n items) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hit with rfl | hit
    · exact itemOk_sound hW hS h'.1
    · exact ih h'.2 it hit

/-- The family of the coefficients of `∑ a, T_a N_a`. -/
def linFam (W : ℕ) (items : List Item) (i : ℕ) : ℤ :=
  (items.map fun it => spFam it.1 (digZ W it.2.1 it.2.2.1) i).sum

theorem linFam_cons (W : ℕ) (it : Item) (items : List Item) (i : ℕ) :
    linFam W (it :: items) i = spFam it.1 (digZ W it.2.1 it.2.2.1) i + linFam W items i := by
  simp [linFam]

theorem digZ_supp {W S n : ℕ} {it : Item} (F : ItemFacts W S n it) (k : ℕ) (hk : it.2.2.2.1 * S ≤ k) :
    digZ W it.2.1 it.2.2.1 k = 0 := by
  unfold digZ
  rw [slot_eq_zero_of_lt W _ _ k F.ltP hk, slot_eq_zero_of_lt W _ _ k F.ltM hk]
  simp

theorem digZ_abs_le {W S n : ℕ} {it : Item} (F : ItemFacts W S n it) (k : ℕ) :
    |digZ W it.2.1 it.2.2.1 k| ≤ (2 : ℤ) ^ it.2.2.2.2.2 := by
  have h1 := F.digP k
  have h2 := F.digM k
  have h3 : ((slot W it.2.1 k : ℕ) : ℤ) < (2 : ℤ) ^ it.2.2.2.2.2 := by exact_mod_cast h1
  have h4 : ((slot W it.2.2.1 k : ℕ) : ℤ) < (2 : ℤ) ^ it.2.2.2.2.2 := by exact_mod_cast h2
  unfold digZ
  rw [abs_le]
  constructor <;> omega

/-- The polynomial of a pair of packed numbers at the point of the test. -/
theorem digZ_val {W S n : ℕ} {it : Item} (F : ItemFacts W S n it) :
    ∑ k ∈ range (it.2.2.2.1 * S), digZ W it.2.1 it.2.2.1 k * (2 : ℤ) ^ (W * k) = (it.2.1 : ℤ) - it.2.2.1 := by
  have h1 := packSum_slot W _ _ F.ltP
  have h2 := packSum_slot W _ _ F.ltM
  have e1 : ((packSum W (it.2.2.2.1 * S) (slot W it.2.1) : ℕ) : ℤ)
      = ∑ k ∈ range (it.2.2.2.1 * S), (slot W it.2.1 k : ℤ) * (2 : ℤ) ^ (W * k) := by
    unfold packSum
    push_cast
    rfl
  have e2 : ((packSum W (it.2.2.2.1 * S) (slot W it.2.2.1) : ℕ) : ℤ)
      = ∑ k ∈ range (it.2.2.2.1 * S), (slot W it.2.2.1 k : ℤ) * (2 : ℤ) ^ (W * k) := by
    unfold packSum
    push_cast
    rfl
  rw [h1] at e1
  rw [h2] at e2
  rw [e1, e2, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by unfold digZ; ring

/-- The value of the family at the point of the test. -/
theorem linFam_val {W S n : ℕ} : ∀ {items : List Item}, (∀ it ∈ items, ItemFacts W S n it) →
    ∑ i ∈ range n, linFam W items i * (2 : ℤ) ^ (W * i)
      = (items.map fun it => toZ (spNum W it.1) * ((it.2.1 : ℤ) - it.2.2.1)).sum := by
  intro items
  induction items with
  | nil => intro _; simp [linFam]
  | cons it items ih =>
    intro h
    have F := h it (List.mem_cons_self ..)
    have hl := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have e : ∀ i, linFam W (it :: items) i * (2 : ℤ) ^ (W * i)
        = spFam it.1 (digZ W it.2.1 it.2.2.1) i * (2 : ℤ) ^ (W * i) + linFam W items i * (2 : ℤ) ^ (W * i) := by
      intro i
      rw [linFam_cons, add_mul]
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, hl, List.map_cons, List.sum_cons]
    congr 1
    have h3 := spFam_ev (R := ℤ) (fun i => (2 : ℤ) ^ (W * i)) (fun t => (2 : ℤ) ^ (W * t))
      (digZ W it.2.1 it.2.2.1) (it.2.2.2.1 * S) n (digZ_supp F) it.1
      (fun x hx => ⟨(F.terms x hx).1, fun k _ _ => by rw [← pow_add, Nat.mul_add]⟩)
    simp only [Int.cast_id] at h3
    rw [h3, toZ_spNum, digZ_val F]

/-- The family is below the bound of the test. -/
theorem linFam_bound {W S n : ℕ} (i : ℕ) : ∀ {items : List Item}, (∀ it ∈ items, ItemFacts W S n it) →
    |linFam W items i| ≤ (linBound items : ℤ) := by
  intro items
  induction items with
  | nil => intro _; simp [linFam, linBound]
  | cons it items ih =>
    intro h
    have F := h it (List.mem_cons_self ..)
    have hl := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have h1 := spFam_abs_le (digZ W it.2.1 it.2.2.1) ((2 : ℤ) ^ it.2.2.2.2.2) (digZ_abs_le F) i it.1
    have e : linBound (it :: items) = spL1 it.1 <<< it.2.2.2.2.2 + linBound items := rfl
    rw [linFam_cons, e, Nat.shiftLeft_eq]
    have h2 := abs_add_le (spFam it.1 (digZ W it.2.1 it.2.2.1) i) (linFam W items i)
    push_cast
    linarith

/-- What `linGo` tests. -/
theorem linGo_sound (W : ℕ) : ∀ (items : List Item) (p n : ℕ), linGo W items p n = true →
    (p : ℤ) - n + (items.map fun it => toZ (spNum W it.1) * ((it.2.1 : ℤ) - it.2.2.1)).sum = 0 := by
  intro items
  induction items with
  | nil =>
    intro p n h
    have : p = n := Nat.eq_of_beq_eq_true h
    simp [this]
  | cons it items ih =>
    intro p n h
    have h' : linGo W items
        (p + (((spNum W it.1).1 - (spNum W it.1).2) * (it.2.1 - it.2.2.1)
          + ((spNum W it.1).2 - (spNum W it.1).1) * (it.2.2.1 - it.2.1)))
        (n + (((spNum W it.1).1 - (spNum W it.1).2) * (it.2.2.1 - it.2.1)
          + ((spNum W it.1).2 - (spNum W it.1).1) * (it.2.1 - it.2.2.1))) = true := h
    have h1 := ih _ _ h'
    rw [List.map_cons, List.sum_cons]
    have a := monus_cast (spNum W it.1).1 (spNum W it.1).2
    have b := monus_cast it.2.1 it.2.2.1
    have ht : toZ (spNum W it.1) = ((spNum W it.1).1 : ℤ) - (spNum W it.1).2 := rfl
    rw [ht]
    push_cast at h1
    linear_combination h1 - ((it.2.1 : ℤ) - (it.2.2.1 : ℤ)) * a
      - ((((spNum W it.1).1 - (spNum W it.1).2 : ℕ) : ℤ) - (((spNum W it.1).2 - (spNum W it.1).1 : ℕ) : ℤ)) * b

/-! ## The value of the family at a point -/

/-- The monomial at the position `i`: `s ^ p * u ^ j` for `i = p * S + j`, `j < S`. -/
def chi {R : Type*} [CommRing R] (S : ℕ) (s u : R) (i : ℕ) : R := s ^ (i / S) * u ^ (i % S)

/-- A shift that stays inside the rows multiplies the monomial. -/
theorem chi_add {R : Type*} [CommRing R] (S : ℕ) (s u : R) (hS : 0 < S) (t k : ℕ) (h : t % S + k % S < S) :
    chi S s u (t + k) = chi S s u t * chi S s u k := by
  unfold chi
  have h1 : (t + k) / S = t / S + k / S := by
    rw [Nat.add_div hS, if_neg (by omega), add_zero]
  have h2 : (t + k) % S = t % S + k % S := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt h]
  rw [h1, h2, pow_add, pow_add]
  ring

/-- The polynomial of the item `(T, P, M, np, Sa, k)` at the point `(s, u)`. -/
def polyEv {R : Type*} [CommRing R] (W S : ℕ) (s u : R) (it : Item) : R :=
  ∑ k ∈ range (it.2.2.2.1 * S), (digZ W it.2.1 it.2.2.1 k : R) * chi S s u k

/-- The value of the family at the point `(s, u)`. -/
theorem linFam_ev {R : Type*} [CommRing R] {W S n : ℕ} (hS : 0 < S) (s u : R) : ∀ {items : List Item},
    (∀ it ∈ items, ItemFacts W S n it) →
    ∑ i ∈ range n, (linFam W items i : R) * chi S s u i
      = (items.map fun it => spEv (chi S s u) it.1 * polyEv W S s u it).sum := by
  intro items
  induction items with
  | nil => intro _; simp [linFam]
  | cons it items ih =>
    intro h
    have F := h it (List.mem_cons_self ..)
    have hl := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    have e : ∀ i, (linFam W (it :: items) i : R) * chi S s u i
        = (spFam it.1 (digZ W it.2.1 it.2.2.1) i : R) * chi S s u i + (linFam W items i : R) * chi S s u i := by
      intro i
      rw [linFam_cons, Int.cast_add, add_mul]
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, hl, List.map_cons, List.sum_cons]
    congr 1
    refine spFam_ev (chi S s u) (chi S s u) (digZ W it.2.1 it.2.2.1) (it.2.2.2.1 * S) n (digZ_supp F) it.1
      (fun x hx => ⟨(F.terms x hx).1, fun k _ hk => chi_add S s u hS x.1 k ?_⟩)
    have h2 := (F.terms x hx).2
    by_contra hc
    have hpad : it.2.2.2.2.1 ≤ k % S := by omega
    apply hk
    unfold digZ
    rw [F.padP k hpad, F.padM k hpad]
    simp

/-- **Soundness of the test.** -/
theorem linB_sound {W S n : ℕ} {items : List Item} (h : linB W S n items = true) {R : Type*} [CommRing R]
    (s u : R) : (items.map fun it => spEv (chi S s u) it.1 * polyEv W S s u it).sum = 0 := by
  have h' : (Nat.ble 1 W && Nat.ble 1 S && itemsOk W S n items && Nat.blt (linBound items) (1 <<< W)
      && linGo W items 0 0) = true := h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨hW, hS⟩, hok⟩, hb⟩, hgo⟩ := h'
  have hW' : 0 < W := Nat.le_of_ble_eq_true hW
  have hS' : 0 < S := Nat.le_of_ble_eq_true hS
  have F := itemsOk_sound hW' hS' hok
  have hbound : (linBound items : ℤ) < (2 : ℤ) ^ W := by
    have := Nat.blt_eq.mp hb
    rw [Nat.one_shiftLeft] at this
    exact_mod_cast this
  have hval := linFam_val F
  have hgo' := linGo_sound W items 0 0 hgo
  simp only [Nat.cast_zero, sub_zero, zero_add] at hgo'
  rw [hgo'] at hval
  have e : ∑ i ∈ range n, linFam W items i * ((2 : ℤ) ^ W) ^ i = 0 := by
    rw [← hval]
    exact sum_congr rfl fun i _ => by rw [pow_mul]
  have hz := digits_zero ((2 : ℤ) ^ W) (by
      have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ W := pow_le_pow_right₀ (by norm_num) hW'
      omega) n (linFam W items)
    (fun i _ => lt_of_le_of_lt (linFam_bound i F) hbound) e
  rw [← linFam_ev hS' s u F]
  exact sum_eq_zero fun i hi => by rw [hz i (mem_range.mp hi), Int.cast_zero, zero_mul]

theorem linB_pos {W S n : ℕ} {items : List Item} (h : linB W S n items = true) : 0 < W ∧ 0 < S := by
  have h' : (Nat.ble 1 W && Nat.ble 1 S && itemsOk W S n items && Nat.blt (linBound items) (1 <<< W)
      && linGo W items 0 0) = true := h
  simp only [Bool.and_eq_true] at h'
  exact ⟨Nat.le_of_ble_eq_true h'.1.1.1.1, Nat.le_of_ble_eq_true h'.1.1.1.2⟩

theorem linB_facts {W S n : ℕ} {items : List Item} (h : linB W S n items = true) :
    ∀ it ∈ items, ItemFacts W S n it := by
  have h' : (Nat.ble 1 W && Nat.ble 1 S && itemsOk W S n items && Nat.blt (linBound items) (1 <<< W)
      && linGo W items 0 0) = true := h
  simp only [Bool.and_eq_true] at h'
  exact itemsOk_sound (Nat.le_of_ble_eq_true h'.1.1.1.1) (Nat.le_of_ble_eq_true h'.1.1.1.2) h'.1.1.2

/-! ## The slots of a product with a sparse polynomial with natural coefficients -/

/-- The coefficient at the position `i` of the product of the positive parts of the sparse polynomial `l` and
the polynomial with the natural coefficients `f`. -/
def spFamN (l : List (ℕ × ℕ × ℕ)) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  (l.map fun x => if x.1 ≤ i then x.2.1 * f (i - x.1) else 0).sum

theorem spFamN_cons (x : ℕ × ℕ × ℕ) (l : List (ℕ × ℕ × ℕ)) (f : ℕ → ℕ) (i : ℕ) :
    spFamN (x :: l) f i = (if x.1 ≤ i then x.2.1 * f (i - x.1) else 0) + spFamN l f i := by
  simp [spFamN]

theorem spFamN_cast (f : ℕ → ℕ) (i : ℕ) : ∀ l : List (ℕ × ℕ × ℕ), (∀ x ∈ l, x.2.2 = 0) →
    ((spFamN l f i : ℕ) : ℤ) = spFam l (fun k => (f k : ℤ)) i := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    rw [spFamN_cons, spFam_cons, ← ih fun y hy => h y (List.mem_cons_of_mem _ hy),
      h x (List.mem_cons_self ..)]
    by_cases hx : x.1 ≤ i
    · rw [if_pos hx, if_pos hx]
      push_cast
      ring
    · rw [if_neg hx, if_neg hx]
      push_cast
      ring

theorem spFamN_le (f : ℕ → ℕ) (K : ℕ) (hK : ∀ k, f k ≤ K) (i : ℕ) : ∀ l : List (ℕ × ℕ × ℕ),
    spFamN l f i ≤ spL1 l * K := by
  intro l
  induction l with
  | nil => simp [spFamN, spL1]
  | cons x l ih =>
    rw [spFamN_cons, spL1_cons]
    have h1 : (if x.1 ≤ i then x.2.1 * f (i - x.1) else 0) ≤ x.2.1 * K := by
      by_cases h : x.1 ≤ i
      · rw [if_pos h]
        exact Nat.mul_le_mul_left _ (hK _)
      · rw [if_neg h]
        exact Nat.zero_le _
    nlinarith

theorem spNum_snd_zero (W : ℕ) : ∀ l : List (ℕ × ℕ × ℕ), (∀ x ∈ l, x.2.2 = 0) → (spNum W l).2 = 0 := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons x l ih =>
    intro h
    rw [spNum_cons]
    show (spNum W l).2 + x.2.2 * 2 ^ (W * x.1) = 0
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy), h x (List.mem_cons_self ..)]
    simp

/-- **The slots of a product with a sparse polynomial.** -/
theorem slot_mul_sp (W na n k N : ℕ) (l : List (ℕ × ℕ × ℕ)) (hl : ∀ x ∈ l, x.2.2 = 0 ∧ x.1 + na ≤ n)
    (hN : N < 2 ^ (W * na)) (hk : ∀ i, slot W N i < 2 ^ k) (hb : spL1 l <<< k < 1 <<< W) (i : ℕ) (hi : i < n) :
    slot W (N * (spNum W l).1) i = spFamN l (slot W N) i := by
  have hval : (N * (spNum W l).1 : ℕ) = packSum W n (spFamN l (slot W N)) := by
    apply Nat.cast_injective (R := ℤ)
    have h1 := spFam_ev (R := ℤ) (fun i => (2 : ℤ) ^ (W * i)) (fun t => (2 : ℤ) ^ (W * t))
      (fun j => (slot W N j : ℤ)) na n
      (fun j hj => by rw [slot_eq_zero_of_lt W N na j hN hj]; rfl) l
      (fun x hx => ⟨(hl x hx).2, fun j _ _ => by rw [← pow_add, Nat.mul_add]⟩)
    simp only [Int.cast_id] at h1
    have h2 : ((packSum W n (spFamN l (slot W N)) : ℕ) : ℤ)
        = ∑ i ∈ range n, spFam l (fun j => (slot W N j : ℤ)) i * (2 : ℤ) ^ (W * i) := by
      unfold packSum
      push_cast
      exact sum_congr rfl fun i _ => by rw [spFamN_cast _ _ l fun x hx => (hl x hx).1]
    have h3 : ((packSum W na (slot W N) : ℕ) : ℤ) = ∑ j ∈ range na, (slot W N j : ℤ) * (2 : ℤ) ^ (W * j) := by
      unfold packSum
      push_cast
      rfl
    rw [packSum_slot W na N hN] at h3
    have h4 := toZ_spNum W l
    simp only [toZ] at h4
    rw [spNum_snd_zero W l fun x hx => (hl x hx).1] at h4
    rw [h2, h1, ← h3, ← h4]
    push_cast
    ring
  have hlt : ∀ j, j < n → spFamN l (slot W N) j < 2 ^ W := by
    intro j _
    have h1 := spFamN_le (slot W N) (2 ^ k) (fun j => (hk j).le) j l
    have h2 : spL1 l * 2 ^ k < 2 ^ W := by
      rw [Nat.shiftLeft_eq, Nat.one_shiftLeft] at hb
      exact hb
    exact lt_of_le_of_lt h1 h2
  rw [hval, slot_packSum W n _ hlt i hi]

/-! ## The sum of the slots -/

/-- The sum of the slots of a number is its remainder modulo `2 ^ W - 1`, if the sum is below `2 ^ W - 1`. -/
theorem digSum_eq (W n N : ℕ) (hN : N < 2 ^ (W * n)) (hs : ∑ i ∈ range n, slot W N i < 2 ^ W - 1) :
    digSum W N = ∑ i ∈ range n, slot W N i := by
  have h1 : N = packSum W n (slot W N) := (packSum_slot W n N hN).symm
  have hm : (2 ^ W) % (2 ^ W - 1) = 1 % (2 ^ W - 1) := by
    have h2w : 2 ^ W - 1 + 1 = 2 ^ W := by
      have := Nat.two_pow_pos W
      omega
    have := Nat.add_mod_left (2 ^ W - 1) 1
    rwa [h2w] at this
  have h2 : ∀ m : ℕ, packSum W m (slot W N) % (2 ^ W - 1) = (∑ i ∈ range m, slot W N i) % (2 ^ W - 1) := by
    intro m
    induction m with
    | zero => simp [packSum]
    | succ m ih =>
      have e : packSum W (m + 1) (slot W N) = packSum W m (slot W N) + slot W N m * 2 ^ (W * m) := by
        unfold packSum
        rw [sum_range_succ]
      have hp : (2 ^ (W * m)) % (2 ^ W - 1) = 1 % (2 ^ W - 1) := by
        rw [pow_mul, Nat.pow_mod, hm, ← Nat.pow_mod, one_pow]
      rw [e, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, hp, ← Nat.mul_mod, mul_one, ← Nat.add_mod]
  show N % mask W = _
  rw [mask_eq]
  conv_lhs => rw [h1]
  rw [h2 n, Nat.mod_eq_of_lt hs]

/-! ## The monomial at a position, and lists from the entries of a list -/

theorem chi_pos {R : Type*} [CommRing R] (S : ℕ) (s u : R) (a b : ℕ) (hb : b < S) :
    chi S s u (a * S + b) = s ^ a * u ^ b := by
  unfold chi
  have hS : 0 < S := by omega
  rw [Nat.mul_comm a S, Nat.mul_add_div hS, Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb]

theorem appL_eq {α : Type} (a b : List α) : appL a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    show x :: appL a b = x :: a ++ b
    rw [ih]
    rfl

theorem termsFrom_nil {α : Type} (f : ℕ → ℕ → List α) (k : ℕ) : termsFrom f [] k = [] := rfl

theorem termsFrom_cons {α : Type} (f : ℕ → ℕ → List α) (m : ℕ) (l : List ℕ) (k : ℕ) :
    termsFrom f (m :: l) k = f k m ++ termsFrom f l (k + 1) := by
  show appL (f k m) (termsFrom f l (Nat.succ k)) = _
  rw [appL_eq]

/-- The value of a list of terms that is built from the entries of a list. -/
theorem spEv_termsFrom {R : Type*} [CommRing R] (φ : ℕ → R) (f : ℕ → ℕ → List (ℕ × ℕ × ℕ)) :
    ∀ (l : List ℕ) (k₀ : ℕ),
      spEv φ (termsFrom f l k₀) = ∑ i ∈ range l.length, spEv φ (f (k₀ + i) (l.getD i 0)) := by
  intro l
  induction l with
  | nil => intro k₀; simp [termsFrom_nil, spEv_nil]
  | cons m l ih =>
    intro k₀
    rw [termsFrom_cons, spEv_append, ih (k₀ + 1), List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show k₀ + 1 + i = k₀ + (i + 1) by omega]

theorem mem_termsFrom {α : Type} (f : ℕ → ℕ → List α) (x : α) : ∀ (l : List ℕ) (k₀ : ℕ),
    x ∈ termsFrom f l k₀ → ∃ i, i < l.length ∧ x ∈ f (k₀ + i) (l.getD i 0) := by
  intro l
  induction l with
  | nil => intro k₀ h; rw [termsFrom_nil] at h; cases h
  | cons m l ih =>
    intro k₀ h
    rw [termsFrom_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, Nat.succ_pos _, by simpa using h⟩
    · obtain ⟨i, hi, hx⟩ := ih (k₀ + 1) h
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      rw [List.getD_cons_succ, show k₀ + (i + 1) = k₀ + 1 + i by omega]
      exact hx

end CAP
