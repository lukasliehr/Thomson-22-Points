import T22.ParamForest

/-! Branch history for both directions of the same unordered pair.
The history is a list of updates to four projections. Nothing about
the order or choice of the cuts is taken on trust. -/
noncomputable section
namespace T22.Price.Chart.Forest
open Rank.Labels
open Rank (Label)
open Rank.Star (Marking)

def hit (i j a b : Label) : Bool :=
  (i == a && j == b) || (i == b && j == a)

theorem hit_iff {i j a b : Label} :
    hit i j a b = true ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  simp [hit]

theorem same_limit {q : ℕ} {i j a b : Label} (h : hit i j a b = true) (n : ℕ) :
    limit q i j n = limit q a b n := by
  rcases hit_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · unfold limit; rw [Rank.edge_swap q i j]

structure History where
  on : Label → Label → Bool
  free : Label → Label → Bool
  lo : Label → Label → ℕ
  hi : Label → Label → ℕ

namespace History
def start : History := ⟨fun _ _ => false,fun _ _ => true,fun _ _ => 0,fun _ _ => 128⟩

def pin (P : History) (i j : Label) (b : Bool) : History where
  on a c := P.on a c || (b && hit i j a c)
  free a c := P.free a c && (b || !hit i j a c)
  lo := P.lo
  hi := P.hi

def bound (P : History) (i j : Label) (k : ℕ) (right : Bool) : History where
  on := P.on
  free := P.free
  lo a b := if right && hit i j a b then k else P.lo a b
  hi a b := if !right && hit i j a b then k else P.hi a b

def Encloses (P : History) (q : ℕ) (D : Cell) : Prop :=
  ∀ W : Marking, D.PossibleIn q W →
  (∀ i j, P.on i j = true → mark W i j = true) ∧
  (∀ i j, mark W i j = true → P.free i j = true) ∧
  (∀ i j, i ≠ j → ∀ t ∈ D.band i j, fits q W i j t →
    (P.lo i j = 0 ∨ limit q i j (P.lo i j) ≤ t) ∧
    (P.hi i j = 128 ∨ t ≤ limit q i j (P.hi i j)))

theorem initial (q : ℕ) : start.Encloses q Cell.start :=
  fun _ _ => ⟨fun _ _ e => (Bool.false_ne_true e).elim,fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => ⟨Or.inl rfl,Or.inl rfl⟩⟩

variable {q : ℕ} {P : History} {D : Cell} {W : Marking} {i j : Label} {k : ℕ}

theorem add_pin (h : Encloses P q D) (e : ∀ W, D.PossibleIn q W → mark W i j = b) :
    Encloses (P.pin i j b) q D := by
  intro W hw
  obtain ⟨a,f,g⟩ := h W hw
  have same (r s : Label) (h : hit i j r s = true) : mark W r s = b := by
    rcases hit_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e _ hw
    · exact (mark_rev hw.1 _ _).trans (e _ hw)
  refine ⟨fun r s hr => ?_,fun r s hr => ?_,g⟩
  · rcases (Bool.or_eq_true _ _).mp hr with hh|hh
    · exact a r s hh
    · obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp hh
      exact (same _ _ y).trans x
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨f _ _ hr,(Bool.or_eq_true _ _).mpr ?_⟩
    by_cases x : hit i j r s = true
    · exact Or.inl ((same _ _ x).symm.trans hr)
    · exact Or.inr (by simp [x])

theorem flagged (h : Encloses P q D) (i j : Label) (b : Bool) :
    Encloses (P.pin i j b) q (D.require i j b) := by
  have e : Encloses P q (D.require i j b) :=
    fun W hw => h W ⟨hw.1,hw.2.1.1,hw.2.2⟩
  exact add_pin e fun _ hw => hw.2.1.2

theorem forget {S : Set ℝ} (hw : (D.bound i j S).PossibleIn q W) :
    D.PossibleIn q W := by
  refine ⟨hw.1,hw.2.1,fun a b e => ?_⟩
  obtain ⟨t,ht,hf⟩ := hw.2.2 a b e
  refine ⟨t,?_,hf⟩
  simp only [Cell.bound] at ht
  split at ht
  · exact ht.1
  · exact ht

theorem clipped (h : Encloses P q D) (i j : Label) (k : ℕ) (right : Bool) :
    Encloses (P.bound i j k right) q
      (D.bound i j (if right then Set.Ici (limit q i j k) else Set.Iic (limit q i j k))) := by
  intro W hw
  obtain ⟨x,y,z⟩ := h W (forget hw)
  refine ⟨x,y,fun a b ne t ht hf => ?_⟩
  by_cases e : hit i j a b = true
  · simp only [Cell.bound,if_pos (hit_iff.mp e)] at ht
    obtain ⟨old,new⟩ := ht
    have same := same_limit (q := q) e k
    cases right
    · simp only [bound,Bool.false_and,Bool.not_false,Bool.true_and,e,if_true,if_false,Bool.false_eq_true]
      exact ⟨(z a b ne t old hf).1,Or.inr (show t ≤ limit q a b k from same ▸
        (show t ≤ limit q i j k from new))⟩
    · simp only [bound,Bool.true_and,Bool.not_true,Bool.false_and,e,if_true,if_false,Bool.false_eq_true]
      exact ⟨Or.inr (show limit q a b k ≤ t from same ▸
        (show limit q i j k ≤ t from new)),(z a b ne t old hf).2⟩
  · simp only [Cell.bound,if_neg (mt hit_iff.mpr e)] at ht
    simp only [bound,Bool.eq_false_iff.mpr e,Bool.and_false,Bool.false_eq_true,if_false]
    exact z a b ne t ht hf

end History
end T22.Price.Chart.Forest
