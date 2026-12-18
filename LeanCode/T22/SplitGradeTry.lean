import T22.SplitGradeMask

/-! Either one contraction blocks the visible rectangle, or the
individual edges have their own checked tickets. A hypothesized
counterexample rules out all edges meeting a reserved high marker. -/
noncomputable section
namespace T22.Split.Refined
open Layers Stars Rank.Labels CAP CAP.Enum
open Sharing (quality hint shade)

def banned (n m t : ℕ) :=
  if Nat.ble 26 (Nat.add (Nat.succ n) (population m)) then Nat.xor m (mask 22) else t

def joint (u : ℕ) := Nat.beq (Nat.shiftRight u 185) 4294967295

def verify (dst : Flat) (q n m t p u s r : ℕ) :=
  let i := neighbor u s
  let j := neighbor u r
  let a := center u
  !live q m t a i j ||
    (if joint u then shade q i j (hint u 0) (hint u 1)
     else use (cutWord u s r) fun w => Stars.attempt dst q n a i j w p)

def checkMark (dst : Flat) (q n m t p u : ℕ) :=
  let test := verify dst q n m t p u
  use (parent q (center u)) fun row =>
    Nat.beq (population row) 4 && included row (Rect.label4 u) &&
    Rect.noDiag q u &&
    (!joint u || quality (parent q) (hint u 0) (hint u 1) (hint u 2) (hint u 3) (hint u 4)) &&
    (wide q m t u || (test 0 1 && test 0 3 && test 1 2 && test 2 3))

variable {q n m t p u s r : ℕ} {a b i j : Vertex} {dst : Flat}

theorem permitted7 (hn : n < 22) (free : Vacant q n) (res : Reserved 7 q t)
    (first : First (marked m) (n+1) a b)
    (corn : Corners (edge q) i j a b)
    (cap : ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ 7) :
    (avoid m (banned n m t) a).testBit b.val = false := by
  unfold banned
  split
  next test =>
    have bm := first.2.2 (by
      have z := Nat.ble_eq.mp test
      rw [pop_marked,Nat.add_eq] at z
      omega)
    have lt := first.2.1 bm
    simp only [avoid,Nat.lor_eq,Nat.land_eq,Nat.xor_eq,Nat.testBit_or,Nat.testBit_xor,
      Nat.testBit_and,marked_mem.mp bm,mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true b.isLt,
      decide_eq_false (show ¬ b.val < a.val.succ by omega)]
    rfl
  next => exact permitted hn free res first corn cap

theorem head_ok (hq : layout q = true) (h : checkMark dst q n m t p u = true) :
    (hood (edge q) (center u)).card = 4 ∧
    ∀ k, edge q k (center u) = true → ∃ r < 4, neighbor u r = k := by
  simp only [checkMark,use_eq,Bool.and_eq_true,Rect.label_eq] at h
  obtain ⟨pop,inc⟩ := h.1.1.1
  refine ⟨?_,fun k e => (labels_ok _ _ k).mp
    (incl inc _ ((parent_adj hq _ _).trans ((edge_sym q _ _).trans e)))⟩
  rw [← parent_eq hq,← pop_degree]
  exact Nat.beq_eq.mp pop

theorem crosses (hq : layout q = true)
    (h : checkMark dst q n m t p u = true)
    (hs : s < r) (hr : r < 4)
    (ij : edge q (neighbor u s) (neighbor u r) = true)
    (keep : live q m t (center u) (neighbor u s) (neighbor u r) = true) :
    verify dst q n m t p u s r = true := by
  simp only [checkMark,use_eq,Bool.and_eq_true] at h
  have dia := h.1.1.2
  have edge : testEdge (parent q) (neighbor u s) (neighbor u r) = true :=
    (bit_iff _ _).trans ((parent_adj hq _ _).trans ij)
  have c : Rect.Cross s r := by
    have choices : (s=0 ∧ r=2) ∨ (s=1 ∧ r=3) ∨ Rect.Cross s r := by unfold Rect.Cross;omega
    obtain ⟨d0,d1⟩ := Bool.and_eq_true_iff.mp dia
    rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|t
    · rw [edge] at d0;contradiction
    · rw [edge] at d1;contradiction
    · exact t
  have z := (Bool.or_eq_true_iff.mp h.2).resolve_left (by rw [not_wide c keep];decide)
  simp only [Bool.and_eq_true] at z
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z.1.1.1
  · exact z.1.1.2
  · exact z.1.2
  · exact z.2

theorem single (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (h : checkMark dst q n m t p u = true)
    (hs : s < r) (hr : r < 4)
    (ij : edge q (neighbor u s) (neighbor u r) = true)
    (corn : Corners (edge q) (neighbor u s) (neighbor u r) (center u) b)
    (openBit : (avoid m t (center u)).testBit b.val = false)
    (best : Both (Layers.star (edge q) n (neighbor u s) (neighbor u r)) n (neighbor u s) (neighbor u r))
    (cap : Budget (Layers.star (edge q) n (neighbor u s) (neighbor u r)) (n+1)) :
    ∃ g, Same (Layers.star (edge q) n (neighbor u s) (neighbor u r)) (edge g) ∧
      EligibleTarget (n+1) dst g := by
  have live' := live_ok hq corn.2.2.2.1 corn.2.2.2.2 openBit
  have ok := crosses hq h hs hr ij live'
  simp only [verify,live',Bool.not_true,Bool.false_or,use_eq] at ok
  split at ok
  next both =>
    simp only [checkMark,use_eq,Bool.and_eq_true] at h
    have good := (Bool.or_eq_true_iff.mp h.1.2).resolve_left (by rw [both];decide)
    have source := (parent_eq hq) ▸ Sharing.quality_ok good
    exfalso
    rcases best with l|r'
    · obtain ⟨x,y,d⟩ := Sharing.shade_ok hq ok
      exact Sharing.blocks free hn ij corn source x y d cap l
    · rw [Sharing.flip] at ok
      obtain ⟨x,y,d⟩ := Sharing.shade_ok hq ok
      rw [swapped] at r' cap
      exact Sharing.blocks free hn ((edge_sym q _ _).trans ij)
        (a:=center u) (b:=b) ⟨corn.1,corn.2.2.1,corn.2.1,corn.2.2.2.2,corn.2.2.2.1⟩
        source x y d cap r'
  next =>
    obtain ⟨g,same,mem⟩ := attempt_ok hq free hn ok best cap
    exact ⟨g,same,.inl mem⟩

theorem all_edges (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (res : Reserved 7 q t)
    (h : checkMark dst q n m (banned n m t) p u = true)
    (first : First (marked m) (n+1) (center u) b)
    (ij : edge q i j = true) (corn : Corners (edge q) i j (center u) b)
    (best : Best (Layers.star (edge q) n i j) i (vertex n))
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) :
    ∃ g, Same (Layers.star (edge q) n i j) (edge g) ∧ EligibleTarget (n+1) dst g := by
  by_cases c : ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ 7
  · have openBit := permitted7 hn free res first corn c
    have find := (head_ok hq h).2
    obtain ⟨s,hs,rfl⟩ := find i corn.2.1
    obtain ⟨r,hr,rfl⟩ := find j corn.2.2.1
    rcases lt_trichotomy s r with l|e|g
    · exact single hq hn free h l hr ij corn openBit (.inl best) cap
    · rw [e] at ij
      exact (Sharing.distinct ij rfl).elim
    · rw [swapped] at best cap ⊢
      exact single hq hn free h g hs ((edge_sym q _ _).trans ij)
        ⟨corn.1,corn.2.2.1,corn.2.1,corn.2.2.2.2,corn.2.2.2.1⟩ openBit (.inr best) cap
  · exact impossible free hn ij c

end T22.Split.Refined
#print axioms T22.Split.Refined.all_edges
