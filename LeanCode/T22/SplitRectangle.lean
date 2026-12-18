import T22.SplitStarSlice

/-! N16 Graph.Tail.Rectangle suggests certifying the whole product of
two sets of possible endpoints by agreement on a shared projection.
The two sides here are the opposite pairs in a four-vertex link. A
zero intersection above the marker rules out all four crossing edges.
The fixed positions follow the N15 Graph.ReplayReuse.Turbo approach. -/
noncomputable section
namespace T22.Split.Rect
open Layers Stars CAP CAP.Enum T22.Rank.Labels

def box (x z y w : ℕ) := Nat.land (Nat.lor x z) (Nat.lor y w)
def rails (q m u : ℕ) :=
  let r := fun i => parent q (neighbor u i)
  Nat.land m (box (r 0) (r 2) (r 1) (r 3))

def clear (q m u : ℕ) (sat : Bool) :=
  sat && Nat.blt (rails q m u) (bitAt (Nat.succ (center u).val))

def noDiag (q u : ℕ) :=
  !testEdge (parent q) (neighbor u 0) (neighbor u 2) &&
  !testEdge (parent q) (neighbor u 1) (neighbor u 3)

def links (dst : Flat) (q n m p : ℕ) (sat : Bool) (u : ℕ) :=
  let f := perEdge dst q n m p u sat
  noDiag q u && (clear q m u sat || (f 0 1 && f 0 3 && f 1 2 && f 2 3))

def label4 (u : ℕ) :=
  Nat.lor (Nat.lor (bitAt (neighbor u 0).val) (bitAt (neighbor u 1).val))
    (Nat.lor (bitAt (neighbor u 2).val) (bitAt (neighbor u 3).val))

def tasks (dst : Flat) (q n m p : ℕ) (sat : Bool) (u : ℕ) :=
  use (parent q (center u)) fun r =>
    Nat.beq (population r) 4 && included r (label4 u) && links dst q n m p sat u

theorem label_eq (u : ℕ) : label4 u = labels (neighbor u) 4 := by
  have h (f : ℕ → Vertex) (k : ℕ) :
      labels f (k+1) = labels f k ||| bitAt (f k).val := rfl
  rw [show 4 = 3+1 from rfl,h,show 3 = 2+1 from rfl,h,show 2 = 1+1 from rfl,h,
    show 1 = 0+1 from rfl,h,show labels (neighbor u) 0 = 0 from rfl]
  simp only [label4,Nat.lor_eq,Nat.zero_or,Nat.or_assoc]

def Cross (s t : ℕ) :=
  (s=0 ∧ t=1) ∨ (s=0 ∧ t=3) ∨ (s=1 ∧ t=2) ∨ (s=2 ∧ t=3)

variable {q u m n p s t : ℕ} {sat : Bool} {dst : Flat}

theorem subset (cross : Cross s t) :
    Nat.land m (Nat.land (parent q (neighbor u s)) (parent q (neighbor u t))) ≤
      rails q m u := by
  apply Nat.le_of_testBit
  intro i hi
  simp only [rails,box,Nat.land_eq,Nat.lor_eq,Nat.testBit_and,Nat.testBit_or,
    Bool.and_eq_true,Bool.or_eq_true] at hi ⊢
  rcases cross with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

theorem crossed (h : clear q m u sat = true) (c : Cross s t) :
    perEdge dst q n m p u sat s t = true := by
  obtain ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp h
  have r := Nat.blt_eq.mp hr
  have ne : Nat.ble (bitAt (Nat.succ (center u).val))
      (Nat.land m (Nat.land (parent q (neighbor u s)) (parent q (neighbor u t)))) = false :=
    Bool.eq_false_iff.mpr fun he => (Nat.ble_eq.mp he).not_gt (lt_of_le_of_lt (subset c) r)
  simp only [perEdge,eligible,hs,ne,Bool.not_true,Bool.false_or,Bool.and_false,Bool.not_false,Bool.true_or]

theorem links_ok (h : links dst q n m p sat u = true) :
    allBelow (fun t => allBelow (fun s => perEdge dst q n m p u sat s t) t) 4 = true := by
  have ⟨d,rest⟩ := Bool.and_eq_true_iff.mp h
  have ⟨d0,d1⟩ := Bool.and_eq_true_iff.mp d
  rw [Bool.not_eq_true'] at d0 d1
  apply (allBelow_iff _ _).mpr
  intro t ht
  apply (allBelow_iff _ _).mpr
  intro s hs
  have cases : s=0 ∧ t=2 ∨ s=1 ∧ t=3 ∨ Cross s t := by unfold Cross;omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|cross
  · simp only [perEdge,eligible,d0,Bool.false_and,Bool.not_false,Bool.true_or]
  · simp only [perEdge,eligible,d1,Bool.false_and,Bool.not_false,Bool.true_or]
  · rcases Bool.or_eq_true_iff.mp rest with done|keep
    · exact crossed done cross
    · simp only [Bool.and_eq_true] at keep
      rcases cross with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact keep.1.1.1
      · exact keep.1.1.2
      · exact keep.1.2
      · exact keep.2

theorem tasks_ok (h : tasks dst q n m p sat u = true) : Stars.tasks dst q n m p sat u = true := by
  simp only [tasks,use_eq,label_eq,Bool.and_eq_true] at h
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr h.1,links_ok h.2⟩

end T22.Split.Rect
#print axioms T22.Split.Rect.tasks_ok
