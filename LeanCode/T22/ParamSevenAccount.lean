import T22.ForceValTotals
import T22.ForceValScalar

/-! The radial bounds are independent of the additional transfer
among the 28 spoke pairs. Add an arbitrary triple charge whose total
is nonpositive, and do the same root-square accounting as for C07. -/
noncomputable section
namespace T22.ForceVal.Data
open Finset T22.Rank.TripleSum T22.ForceLocal
open Rank hiding gram
variable (D : Data) (Y : Config)

theorem price_outer {b : ℕ → ForceCross.Table} (hv : D.RadialOK b) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.795) {i j : I} (h : i < j) :
    D.base Y i j + rootPair (D.corrected Y) i j ≤ ‖Y i - Y j‖⁻¹ := by
  rw [D.pair_eq Y h.ne ha]
  have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt h)
  have hcl : D.classes j ≠ 2 := kind_ne D.d hj
  have hp := D.radial hv (D.classes i) (D.classes j) (fun h => hcl h.2)
    (gram Y i j) ⟨gram_lower ha i j,hc i j h.ne⟩
  rw [rootlen ha] at hp
  linarith only [hp]

theorem price_part {b : ℕ → ForceCross.Table} (hv : D.RadialOK b) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.795) {i j k : I}
    (h : i ≠ j) (g : i ≠ k) :
    D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  rw [corrected, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, D.S_eq Y h g, mixed_eq _ _ h, term]
  have ht := D.inverse hv (gram Y i k) ⟨gram_lower ha i k,hc _ _ g⟩
  rw [rootlen ha] at ht
  have hb : |D.weight (D.classes i) (D.classes j) (gram Y i j)| ≤
      norm1 (D.directed (D.classes i) (D.classes j)) :=
    scaled_bound _ (arg_abs ⟨gram_lower ha i j,hc _ _ h⟩)
  simpa only [weights, force, neg_mul, sub_neg_eq_add] using
    add_le_add_right (estimate (mixed_abs ha i j k) hb ht)
      (D.angular (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k))

theorem price_mixed {b : ℕ → ForceCross.Table} (hv : D.RadialOK b) (ha : admissible Y)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.795)
    {i j k : I} (h : i < j) (g : j < k) :
    rootMixed (D.corrected Y) i j k ≤
      D.mixed (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) := by
  have ht : ∀ i j k, i ≠ j → i ≠ k → D.corrected Y i j k ≤
      D.term (D.classes i) (D.classes j) (D.classes k) (gram Y i j) (gram Y i k) (gram Y j k) :=
    fun _ _ _ hi hj => D.price_part Y hv ha hc hi hj
  have hn := add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (ht i j k h.ne (h.trans g).ne) (ht i k j (h.trans g).ne h.ne))
      (ht j i k h.ne' g.ne)) (ht j k i g.ne h.ne'))
    (ht k i j (h.trans g).ne' g.ne')) (ht k j i g.ne' (h.trans g).ne')
  simpa only [rootMixed, mixed, show gram Y j i = gram Y i j from real_inner_comm _ _,
    show gram Y k i = gram Y i k from real_inner_comm _ _,
    show gram Y k j = gram Y j k from real_inner_comm _ _] using hn

theorem price_lower {b : ℕ → ForceCross.Table} (hv : D.RadialOK b) (hb : balanced D.d) (ha : admissible Y)
    (hs : Stationary Y) {a : Triple} (hl : triples a ≤ 0)
    (hm : D.mu = 0) (test : ∀ i j k : I, i < j → j < k →
      0 ≤ D.slack (D.classes i) (D.classes j) (D.classes k)
        (gram Y i j) (gram Y i k) (gram Y j k) + a i j k)
    (hc : ∀ i j, i ≠ j → gram Y i j ≤ 0.795) :
    (D.income:ℝ)/(2^48*10^10) ≤ energy Y := by
  have hp (i j : I) (h : i < j) : shareSum (D.distributed Y) i j +
      rootPair (D.corrected Y) i j + D.zpair Y i j ≤ ‖Y i - Y j‖⁻¹ + 0 + 0 := by
    have he : shareSum (D.distributed Y) i j = D.base Y i j - D.zpair Y i j :=
      if hi : i = 0 then by subst i; exact D.from_pole Y hb h.ne'
      else D.others Y h hi
    linarith only [he, D.price_outer Y hv ha hc h]
  have claim' (i j k : I) (h : i < j) (g : j < k) :
      D.bound i j k + rootMixed (D.corrected Y) i j k ≤ shares (D.distributed Y) i j k + a i j k := by
    have hs' := test i j k h g
    have hr := D.price_mixed Y hv ha hc h g
    have hz (x y z : Cl) (u : ℝ) : D.adjust x y z u = 0 := by simp [adjust,hm]
    simp only [slack,hz,add_zero] at hs'
    change D.constant _ _ _ + _ ≤
      D.share (D.classes i) (D.classes j) (D.classes k) (gram Y i j) +
      D.share (D.classes i) (D.classes k) (D.classes j) (gram Y i k) +
      D.share (D.classes j) (D.classes k) (D.classes i) (gram Y j k) + a i j k
    linarith only [hs',hr]
  have ht := account (Y:=Y) (D.distributed Y) (rootMixed (D.corrected Y)) D.bound
    a (rootPair (D.corrected Y)) (D.zpair Y) (fun _ _ => 0) (fun _ _ => 0)
    (rootConst (D.corrected Y)) 0
    (corrected_pos ha hs (D.roots Y) (D.weights Y))
    (D.zone_pos Y ha) hp claim'
  have hz : pairs (fun _ _ => (0:ℝ)) = 0 := by simp [pairs]
  simp only [D.income_eq, D.zero Y, hz, sub_zero, add_zero] at ht
  linarith only [ht,hl]

end T22.ForceVal.Data
#print axioms T22.ForceVal.Data.price_lower
