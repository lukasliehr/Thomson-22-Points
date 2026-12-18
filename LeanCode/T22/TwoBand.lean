import T22.TwoPartition
import T22.ForcePlainData

/-! Affine interpolation uses the same two nonnegative weights in the
twenty inequalities. A common neighbor is on the selected normal side.
Every other label can be swapped into the first slot. -/
noncomputable section
namespace T22.Two
open Real Rank Rank.TripleSum Finset ForceBern DrawingCounts
open Force (others)
open ForcePlain (w435 w475 w515)
open scoped RealInnerProductSpace

def interval := Set.Icc (-1:ℝ) 0.795
def mix (r s : Witness) (l u t a b v χ : ℝ) :=
  (u-t)*marked r t a b v χ + (t-l)*marked s t a b v χ

def Band (r s : Witness) (l u : ℝ) :=
  ∀ t ∈ Set.Icc l u, ∀ a ∈ interval, ∀ b ∈ interval, ∀ v : ℝ, v^2 = det t a b →
    (a ≤ 0.475 → 0 ≤ mix r s l u t a b v 0) ∧
    (0.475 ≤ a → 0.475 ≤ b → 0 ≤ v → 0 ≤ mix r s l u t a b v 1)

def Bands := Band w435 w475 0.435 0.475 ∧ Band w475 w515 0.475 0.515

theorem flip (r s : Witness) (l u t a b v χ : ℝ) :
    mix r s l u t b a v χ = mix r s l u t a b v χ := by
  have e (w : Witness) : marked w t b a v χ = marked w t a b v χ := by
    unfold marked slack adjust aperture vertical
    ring
  rw [mix,mix,e,e]

variable {Y : Config} {i j c : I} {n : V} {l u : ℝ} {r s : Witness}

theorem marked_nonnegative (ha : admissible Y) (hu : Force.Cap Y 0.795)
    (hc : neighbors Y i ∩ neighbors Y j = {c}) (ht : gram Y i j ∈ Set.Icc l u)
    (hb : Band r s l u) (hv : 0 ≤ signed Y i j n c)
    (hd : ∀ k, signed Y i j n k ^ 2 = det (gram Y i j) (gram Y i k) (gram Y j k)) :
    0 ≤ (u-gram Y i j)*sumMarked Y i j c n r + (gram Y i j-l)*sumMarked Y i j c n s := by
  simp only [sumMarked,mul_sum,← sum_add_distrib]
  refine sum_nonneg fun k hk => ?_
  have hki := (mem_erase.mp (mem_erase.mp hk).2).1
  have hkj := (mem_erase.mp hk).1
  let a := gram Y i k
  let b := gram Y j k
  let v := signed Y i j n k
  have ia := lohi ha hu hki.symm
  have ib := lohi ha hu hkj.symm
  have check := hb _ ht _ ia _ ib _ (hd k)
  have e : k = c ↔ 0.475 ≤ a ∧ 0.475 ≤ b := by
    rw [← mem_singleton,← hc,mem_inter,mem_neighbors,mem_neighbors]
    exact ⟨fun h => ⟨h.1.2,h.2.2⟩, fun h => ⟨⟨hki,h.1⟩,⟨hkj,h.2⟩⟩⟩
  by_cases h : k = c
  · rw [if_pos h]
    exact check.2 (e.mp h).1 (e.mp h).2 (h.symm ▸ hv)
  rw [if_neg h]
  by_cases h₁ : a ≤ 0.475
  · exact check.1 h₁
  have h₂ : b ≤ 0.475 := le_of_not_ge fun h₂ => h (e.mpr ⟨le_of_not_ge h₁,h₂⟩)
  have hd' : v ^ 2 = det (gram Y i j) b a := (hd k).trans (by unfold det a b; ring)
  exact (hb _ ht _ ib _ ia v hd').1 h₂ |>.trans_eq (flip _ _ _ _ _ _ _ _ _)

theorem exclude (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling)
    (ho : ∀ w ∈ witnesses, Ordinary w) (hij : i < j)
    (hc : neighbors Y i ∩ neighbors Y j = {c}) (ht : gram Y i j ∈ Set.Icc l u)
    (hpos : 0 < 1 - gram Y i j ^ 2)
    (hr : r ∈ witnesses) (hs' : s ∈ witnesses) (hlu : l < u) (hb : Band r s l u) : False := by
  let ε := chooseSign (Y i) (Y j) (Y c)
  let z := oriented (Y i) (Y j) ε
  have he : ε^2 = 1 := sign_sq _ _ _
  have hv : 0 ≤ signed Y i j z c := mul_nonneg (sqrt_nonneg _) (normal_positive _ _ _)
  have hd (k : I) : signed Y i j z k ^ 2 = det (gram Y i j) (gram Y i k) (gram Y j k) :=
    projected_square (ha.2 i) (ha.2 j) (ha.2 k) he hpos
  have hg := marked_nonnegative ha (Force.cap ha hs hu) hc ht hb hv hd
  have hm : c ∈ neighbors Y i ∩ neighbors Y j := hc.symm ▸ mem_singleton_self _
  obtain ⟨a,b⟩ := mem_inter.mp hm
  have hc' : c ∈ others i j :=
    mem_erase.mpr ⟨(mem_neighbors.mp b).1,mem_erase.mpr ⟨(mem_neighbors.mp a).1,mem_univ _⟩⟩
  have hn := negative ha hs hu hr (ho r hr) hij hc' hpos he
  have hn' := negative ha hs hu hs' (ho s hs') hij hc' hpos he
  rcases lt_or_eq_of_le ht.2 with h|h
  · exact hg.not_gt (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg (sub_pos.mpr h) hn)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) hn'.le))
  · exact hg.not_gt (add_neg_of_nonpos_of_neg
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hn.le)
      (mul_neg_of_pos_of_neg (sub_pos.mpr (h.symm ▸ hlu)) hn'))


theorem sorted (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling)
    (ho : ∀ w ∈ witnesses, Ordinary w) (hb : Bands) (hij : i < j)
    (ht : gram Y i j ∈ Set.Icc (0.435:ℝ) 0.515) : 2 ≤ common Y i j := by
  have one := Force.one ha hs hu i j hij.ne
    ⟨(by norm_num : (0.115:ℝ) ≤ 0.435).trans ht.1, ht.2.trans (by norm_num : (0.515:ℝ) ≤ 0.626)⟩
  by_contra bad
  have eq : common Y i j = 1 := by omega
  obtain ⟨c,hc⟩ := card_eq_one.mp eq
  have pos : 0 < 1 - gram Y i j ^ 2 := by nlinarith [ht.1,ht.2]
  have mem : w435 ∈ witnesses ∧ w475 ∈ witnesses ∧ w515 ∈ witnesses := by
    change w435 ∈ [w435,w475,w515] ∧ w475 ∈ [w435,w475,w515] ∧ w515 ∈ [w435,w475,w515]
    exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  rcases le_total (gram Y i j) (0.475:ℝ) with e|e
  · exact exclude ha hs hu ho hij hc ⟨ht.1,e⟩ pos mem.1 mem.2.1 (by norm_num) hb.1
  · exact exclude ha hs hu ho hij hc ⟨e,ht.2⟩ pos mem.2.1 mem.2.2 (by norm_num) hb.2

theorem sufficient (ho : ∀ w ∈ witnesses, Ordinary w) (hb : Bands)
    (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ ceiling) : Force.Two Y := by
  intro i j hij ht
  rcases lt_or_gt_of_ne hij with e|e
  · exact sorted ha hs hu ho hb e ht
  · rw [Force.gram_symm Y i j] at ht
    rw [DrawingCounts.common,inter_comm]
    exact sorted ha hs hu ho hb e ht

#print axioms sufficient
end T22.Two
