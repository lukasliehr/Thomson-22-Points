import T22.PriceScene

/-! Simultaneous binary choices of markings and closed product cuts.
Each leaf uses projections of one common cell onto stars, pairs and
triangles. Constraints proved for one child are never used on its sibling. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open Rank (pairs charge Pairs Label)
open Rank.Star (Marking)
open scoped RealInnerProductSpace Classical

structure Cell where
  free : Marking → Prop
  band : Label → Label → Set ℝ

namespace Cell

def start : Cell := ⟨fun _ => True, fun _ _ => Set.univ⟩

def require (d : Cell) (i j : Label) (b : Bool) : Cell :=
  ⟨fun W => d.free W ∧ decide (j ∈ W i) = b,d.band⟩

def bound (d : Cell) (i j : Label) (S : Set ℝ) : Cell :=
  ⟨d.free,fun k l => if (i=k ∧ j=l) ∨ (i=l ∧ j=k) then d.band k l ∩ S else d.band k l⟩

def Holds (d : Cell) (Y : Config) (q : ℕ) :=
  d.free (actual Y q) ∧ ∀ i j, ⟪Y i,Y j⟫ ∈ d.band i j

def PossibleIn (d : Cell) (q : ℕ) (W : Marking) :=
  Possible q W ∧ d.free W ∧ ∀ i j, i ≠ j → ∃ t ∈ d.band i j, fits q W i j t

variable {Y : Config} {q : ℕ} {p : Plan} {d : Cell}

theorem within (s : Census.State Y q) (c : Compatible Y q) (n : ¬Census.Full Y q) (h : d.Holds Y q) :
    d.PossibleIn q (actual Y q) :=
  ⟨possible s c n,h.1,fun i j e => ⟨_,h.2 i j,fit_actual s c i j e⟩⟩

theorem below (h : d.Holds Y q) (i j : Label) (S : Set ℝ) (e : ⟪Y i,Y j⟫ ∈ S) :
    (d.bound i j S).Holds Y q :=
  ⟨h.1,fun k l =>
    if r : (i=k ∧ j=l) ∨ (i=l ∧ j=k) then
      have he : ⟪Y k,Y l⟫ ∈ S := r.elim
        (fun ⟨a,b⟩ => by simpa only [a,b] using e)
        (fun ⟨a,b⟩ => by simpa only [a,b,real_inner_comm (Y k) (Y l)] using e)
      by simpa only [bound,if_pos r] using
        (show ⟪Y k,Y l⟫ ∈ d.band k l ∩ S from ⟨h.2 k l,he⟩)
    else by simpa only [bound,if_neg r] using h.2 k l⟩

structure Leaf (d : Cell) (q : ℕ) (p : Plan) : Prop where
  ok : Correct q p
  positive : Positive p.sheet.prices
  star : ∀ W, d.PossibleIn q W → ∀ i, p.sheet.starLo i ≤
    Price.star q p.sheet.prices i (W i)
  triangle : ∀ W, d.PossibleIn q W → ∀ i j k, face q i j k = true →
    ∀ t ∈ d.band i j, ∀ u ∈ d.band i k, ∀ v ∈ d.band j k,
    fits q W i j t → fits q W i k u → fits q W j k v →
    0 ≤ localFee p q W i j k t u v + localFee p q W j k i v t u + localFee p q W k i j u v t
  single : ∀ W, d.PossibleIn q W → ∀ i j, i < j → edge q i j = false →
    ∀ t ∈ d.band i j, fits q W i j t →
    p.subsidy q i j t ≤ 2 * (chargeAt p i j t - rebate q W p.sheet.prices i j - p.sheet.pairLo i j)
  total : ceiling < p.budget

theorem chart_bounds (s : Census.State Y q) (c : Compatible Y q)
    (n : ¬ Census.Full Y q) (h : d.Holds Y q) (l : Leaf d q p) :
    TriangleLower p q Y ∧ SingleLower p q Y :=
  have w := within s c n h
  ⟨fun i j k e =>
    let ⟨a,b⟩ := Bool.and_eq_true_iff.mp e
    let ⟨x,y⟩ := Bool.and_eq_true_iff.mp a
    have r := l.triangle _ w i j k e _ (h.2 i j) _ (h.2 i k) _ (h.2 j k)
      (fit_actual s c _ _ (different x)) (fit_actual s c _ _ (different y))
      (fit_actual s c _ _ (different b))
    have e' := (cyclic_face q i j k).symm.trans e
    have e'' := (cyclic_face q j k i).symm.trans e'
    by simpa only [fee_eq e,fee_eq e',fee_eq e'',real_inner_comm (Y i) (Y j),
      real_inner_comm (Y i) (Y k), real_inner_comm (Y j) (Y k)] using r,
   fun i j e he => l.single _ w i j e he _ (h.2 i j) (fit_actual s c _ _ e.ne)⟩


theorem Leaf.bound (s : Census.State Y q) (c : Compatible Y q)
    (f : Fan Y q) (n : ¬ Census.Full Y q) (h : d.Holds Y q) (l : Leaf d q p) :
    ceiling < energy Y :=
  let ⟨ht,he⟩ := chart_bounds s c n h l
  have hw := admissible_stars s c n
  have stars : (∑ i, p.sheet.starLo i) + bonus p.sheet.prices ≤
      pairs (rebate q (actual Y q) p.sheet.prices) :=
    (add_le_add_left (sum_le_sum (s := univ) fun i _ => l.star _ (within s c n h) i)
      _).trans (slack l.positive hw)
  have hu := summed s f l.ok ht he
  have hz := Rank.zonal_trace p.sheet.F s.minimal.1 (by decide)
  l.total.trans_le (by
    unfold residual at hu
    rw [Rank.pairs_sub, Rank.pairs_sub, charge_sum s p] at hu
    unfold Plan.budget Sheet.total
    linarith only [stars,hu,hz])

inductive Closed (q : ℕ) : Cell → Prop
  | infeasible {d : Cell} (none : ∀ W, ¬d.PossibleIn q W) : Closed q d
  | accept {d : Cell} {p : Plan} (cert : Leaf d q p) : Closed q d
  | flag {d : Cell} (i j : Label)
      (contact : Closed q (d.require i j false))
      (inserted : Closed q (d.require i j true)) : Closed q d
  | cut {d : Cell} (i j : Label) (t : ℝ)
      (lower : Closed q (d.bound i j (Set.Iic t)))
      (upper : Closed q (d.bound i j (Set.Ici t))) : Closed q d


theorem sound (s : Census.State Y q) (c : Compatible Y q)
    (f : Fan Y q) (n : ¬ Census.Full Y q) (proof : Closed q d) :
    d.Holds Y q → ceiling < energy Y := by
  induction proof with
  | infeasible none => exact fun h => (none _ (within s c n h)).elim
  | accept cert => exact fun h => Leaf.bound s c f n h cert
  | flag i j _ _ l r =>
    exact fun h => (Bool.eq_false_or_eq_true (decide (j ∈ actual Y q i))).elim
      (fun e => r ⟨⟨h.1,e⟩,h.2⟩) (fun e => l ⟨⟨h.1,e⟩,h.2⟩)
  | cut i j t _ _ l r =>
    exact fun h => (le_total ⟪Y i,Y j⟫ t).elim
      (fun e => l (below h i j _ e)) (fun e => r (below h i j _ e))

theorem exclude (s : Census.State Y q) (c : Compatible Y q)
    (f : Fan Y q) (n : ¬ Census.Full Y q) (proof : Closed q start) :
    ceiling < energy Y := sound s c f n proof ⟨trivial,fun _ _ => Set.mem_univ _⟩

end Cell
end T22.Price.Chart
