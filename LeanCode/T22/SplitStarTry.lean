import T22.SplitStarWord

/-! A packed edge verdict either finds a cheaper contraction for
both endpoints or gives one checked target and a permutation. -/
noncomputable section
namespace T22.Split.Stars
open Layers CAP T22.Rank.Labels

def quick (z n : ℕ) (a _i _j : Vertex) (w : ℕ) (u : Vertex) :=
  probe (row z) u (vertex n) a (vertex (val w 0))
    (vertex (val w 1)) (vertex (val w 2)) (vertex (val w 3))
    (vertex (val w 4)) (vertex (val w 5))

def compare (z y p : ℕ) :=
  if Nat.beq p 0 then Nat.beq z y
  else passes switches p && Nat.beq z (via switches p y)

def look (dst : Flat) (z w : ℕ) :=
  let k := Nat.land w 2147483647
  Nat.blt k dst.size && compare z (matrix (dst.row k)) (Nat.shiftRight w 31)

def branch (dst : Flat) (z n : ℕ) (a i j : Vertex) (w p : ℕ) :=
  if Nat.blt w 1073741824 then quick z n a i j w i && quick z n a i j w j
  else if Nat.blt w 1073741846 then Gate.over (row z) (Nat.sub w 1073741824)
  else look dst z (slot 220 p (Nat.sub w 1073741846))

def attempt (dst : Flat) (q n : ℕ) (a i j : Vertex) (w p : ℕ) :=
  use (wing q i j) fun r => Nat.blt r 2097152 &&
    use (sew q n r i j) fun z => branch dst z n a i j w p

variable {q n z y p w : ℕ} {a i j : Vertex} {dst : Flat}

theorem compare_ok (h : compare z y p = true) :
    passes switches p = true ∧ z = route switches p y := by
  by_cases e : Nat.beq p 0 = true
  · have hp := Nat.beq_eq.mp e
    have eq : z = y := Nat.beq_eq.mp ((if_pos e).symm.trans h)
    exact ⟨hp.symm ▸ zero_pass,by rw [hp,zero_route,eq]⟩
  · obtain ⟨ok,eq⟩ := Bool.and_eq_true_iff.mp (show
      (passes switches p && Nat.beq z (via switches p y)) = true from (if_neg e).symm.trans h)
    exact ⟨ok,(Nat.beq_eq.mp eq).trans (via_eq _ _ _)⟩

theorem look_ok (h : look dst z w = true) :
    ∃ t, Same (Word (row z)) (edge t) ∧ t ∈ dst.list :=
  let k := Nat.land w 2147483647
  let ⟨bd,ok⟩ := Bool.and_eq_true_iff.mp h
  let ⟨perm,e⟩ := compare_ok ok
  let ⟨σ,hσ⟩ := route_perm _ _ (matrix (dst.row k)) perm
  ⟨dst.row k,⟨σ,fun a b => (slot_bit z a b).trans <| by
      rw [e,hσ]
      exact layout_bit (decorated_layout _) _ _⟩,dst.contains (Nat.blt_eq.mp bd)⟩

def Both (H : AdjTable) (n : ℕ) (i j : Vertex) : Prop :=
  Best H i (vertex n) ∨ Best H j (vertex n)

theorem branch_ok (h : branch dst z n a i j w p = true)
    (best : Both (Word (row z)) n i j) (cap : Budget (Word (row z)) (n+1)) :
    ∃ t, Same (Word (row z)) (edge t) ∧ t ∈ dst.list := by
  unfold branch at h
  split at h
  · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    unfold quick at l r
    exact False.elim (best.elim (probe_sound l) (probe_sound r))
  · split at h
    · exact False.elim (Gate.over_sound h cap.1)
    · exact look_ok h

theorem attempt_ok (hq : layout q = true) (free : Vacant q n) (hn : n < 22)
    (h : attempt dst q n a i j w p = true)
    (best : Both (Layers.star (edge q) n i j) n i j)
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) :
    ∃ t, Same (Layers.star (edge q) n i j) (edge t) ∧ t ∈ dst.list := by
  simp only [attempt,use_eq,Bool.and_eq_true] at h
  rw [←sewn free hq hn (show wing q i j < 2^21 from Nat.blt_eq.mp h.1)] at best cap ⊢
  exact branch_ok h.2 best cap

end T22.Split.Stars
#print axioms T22.Split.Stars.attempt_ok
