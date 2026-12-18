import T22.PriceActual

/-! Once the mesh already has three fours, the sharper count bound
forbids producing any additional four or retaining a seven. A mesh
seven must lose a spoke. A mesh eight must lose two nonconsecutive
spokes, both ending at vertices of mesh degree at least six. -/
noncomputable section
namespace T22.Census.Three
open Finset Rank Rank.Labels Rank.Star

def fours (q : ℕ) : ℕ := (univ.filter fun i => degree q i = 4).card

def ThreeBound (Y : Config) :=
  DrawingCounts.nDeg Y 4 + DrawingCounts.nDeg Y 7 ≤ 3

/-- Graph-theoretic requirements for any candidate assignment. -/
structure Candidate (q : ℕ) (W : Marking) : Prop where
  reverse : ∀ i j, j ∈ W i ↔ i ∈ W j
  present : ∀ i j, j ∈ W i → edge q i j = true
  high : ∀ i j, j ∈ W i → 6 ≤ degree q j
  lower : ∀ i, degree q i - 6 ≤ (W i).card
  upper : ∀ i, (W i).card ≤ degree q i - 5
  independent : ∀ i j k, j ∈ W i → k ∈ W i → edge q j k = false

/-- The cheap necessary test in the final mesh. -/
structure Profile (q : ℕ) : Prop where
  seven : ∀ i, 7 ≤ degree q i → ∃ j, edge q i j = true ∧ 6 ≤ degree q j
  eight : ∀ i, 8 ≤ degree q i →
    ∃ j k, j ≠ k ∧ edge q i j = true ∧ edge q i k = true ∧
      6 ≤ degree q j ∧ 6 ≤ degree q k ∧ edge q j k = false

variable {Y : Config} {q : ℕ} {W : Marking}

theorem exact_fours (s : State Y q) (h : ThreeBound Y) (f : 3 ≤ fours q) :
    (univ.filter fun i => degree q i = 4) =
      (univ.filter fun i => DrawingCounts.degree Y i = 4) ∧
    DrawingCounts.nDeg Y 7 = 0 := by
  have hsub : (univ.filter fun i => degree q i = 4) ⊆
      (univ.filter fun i => DrawingCounts.degree Y i = 4) := by
    intro i hi
    have he := (mem_filter.mp hi).2
    have hl := Price.recovered s i
    exact mem_filter.mpr ⟨mem_univ i,le_antisymm
      (hl.symm.trans_le ((Nat.sub_le ..).trans_eq he)) (s.lower i)⟩
  have hc : fours q ≤ DrawingCounts.nDeg Y 4 := card_le_card hsub
  unfold ThreeBound at h
  exact ⟨eq_of_subset_of_card_le hsub (show DrawingCounts.nDeg Y 4 ≤ fours q by omega),
    by omega⟩

theorem candidate (s : State Y q) (b : Price.Compatible Y q)
    (h : ThreeBound Y) (f : 3 ≤ fours q) : Candidate q (Price.actual Y q) := by
  obtain ⟨eq,none⟩ := exact_fours s h f
  have top (i : Label) : DrawingCounts.degree Y i ≤ 6 := by
    by_contra! hi
    have he : DrawingCounts.degree Y i = 7 := le_antisymm (b.upper i) hi
    have hp : 0 < DrawingCounts.nDeg Y 7 :=
      card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    omega
  have rigid (i : Label) (hm : DrawingCounts.degree Y i = 4) : degree q i = 4 :=
    have hi : i ∈ univ.filter (fun k => degree q k = 4) := by
      rw [eq]
      exact mem_filter.mpr ⟨mem_univ _,hm⟩
    (mem_filter.mp hi).2
  refine ⟨fun _ _ => Price.reverse, fun _ _ t => (Price.inserted.mp t).1,?_,?_,?_,?_⟩
  · intro i j t
    have hne := Price.noFour s t
    have a := s.lower j
    have g := Price.actual_size s j
    have hp : 0 < (Price.actual Y q j).card := card_pos.mpr ⟨i,Price.reverse.mp t⟩
    have hh : DrawingCounts.degree Y j ≠ 4 := fun e => hne (rigid _ e)
    omega
  · intro i
    rw [Price.actual_size s]
    exact Nat.sub_le_sub_left (top i) _
  · intro i
    rw [Price.actual_size s]
    by_cases e : DrawingCounts.degree Y i = 4
    · rw [rigid i e,e]
    · have := s.lower i; omega
  · intro i j k t u
    exact Bool.eq_false_iff.mpr fun a => (Price.inserted.mp u).2.not_ge
      (s.independent i j k (Price.inserted.mp t).1 (Price.inserted.mp u).1
        a (Price.inserted.mp t).2)

theorem Candidate.profile (a : Candidate q W) : Profile q := by
  constructor
  · intro i h
    have h₀ := a.lower i
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (W i).card by omega)
    exact ⟨j,a.present i j hj,a.high i j hj⟩
  · intro i h
    have h₀ := a.lower i
    obtain ⟨j,hj,k,hk,ne⟩ := one_lt_card.mp (show 1 < (W i).card by omega)
    exact ⟨j,k,ne,a.present _ _ hj,a.present _ _ hk,a.high _ _ hj,a.high _ _ hk,
      a.independent i j k hj hk⟩

theorem profile (s : State Y q) (b : Price.Compatible Y q)
    (h : ThreeBound Y) (f : 3 ≤ fours q) : Profile q :=
  (candidate s b h f).profile

end T22.Census.Three
#print axioms T22.Census.Three.profile
