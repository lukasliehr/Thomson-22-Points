import T22.SplitThreePlan

/-! The shifted budget changes the marker threshold only. All edge
indices, the fresh label and the adjacency matrix still use order n.
The direct permutation and shared-obstruction verifiers are reused. -/
noncomputable section
namespace T22.Split.Stars

open Layers CAP CAP.Enum Finset T22.Rank.Labels
variable {n q u m p : ℕ} {a b i j : Vertex} {dst : Flat} {sat : Bool}

theorem tasks_three (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (hsat : sat = true → 26 ≤ (marked m).card+(n+1))
    (h : tasks dst q n m p sat u = true)
    (first : First (marked m) (n+1) (center u) b)
    (ij : edge q i j = true) (corn : Corners (edge q) i j (center u) b)
    (best : Best (Layers.star (edge q) n i j) i (vertex n))
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) :
    ∃ t, Same (Layers.star (edge q) n i j) (edge t) ∧ t ∈ dst.list := by
  have inc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have find (k : Vertex) (e : edge q k (center u) = true) :
      ∃ r < 4, neighbor u r = k :=
    (labels_ok _ _ k).mp (incl inc _ ((parent_adj hq _ _).trans ((edge_sym q _ _).trans e)))
  obtain ⟨s,hs,rfl⟩ := find i corn.2.1
  obtain ⟨t,ht,rfl⟩ := find j corn.2.2.1
  have step (x y : ℕ) (xy : x < y) (hy : y < 4)
      (ok : eligible q m sat (center u) (neighbor u x) (neighbor u y) = true) :
      attempt dst q n (center u) (neighbor u x) (neighbor u y) (cutWord u x y) p = true := by
    have e := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 y hy) x xy
    simpa only [perEdge,ok,use_eq,Bool.not_true,Bool.false_or] using e
  rcases lt_trichotomy s t with l|eq|r
  · exact attempt_ok hq free hn (step s t l ht (eligible_ok hq hsat first ij corn.2.2.2.1 corn.2.2.2.2))
      (Or.inl best) cap
  · rw [eq] at ij
    simp [edge] at ij
  · rw [swapped] at best cap ⊢
    exact attempt_ok hq free hn (step t s r hs (eligible_ok hq hsat first
      ((edge_sym q _ _).trans ij) corn.2.2.2.2 corn.2.2.2.1)) (Or.inr best) cap

end T22.Split.Stars

namespace T22.Split.Sharing
open Layers Stars CAP T22.Rank.Labels
variable {q m n u s t : ℕ} {sat : Bool} {i j x y a b w : Vertex}

theorem checked_three (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (hsat : sat = true → 26 ≤ (marked m).card+(n+1)) (h : checked q m u sat = true)
    (first : First (marked m) (n+1) (center u) b)
    (ij : edge q i j = true) (corn : Corners (edge q) i j (center u) b)
    (best : Best (Layers.star (edge q) n i j) i (vertex n))
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) : False := by
  obtain ⟨hc,good⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1
  have source := (parent_eq hq) ▸ quality_ok good
  have inc := (Bool.and_eq_true_iff.mp hc).2
  rw [Rect.label_eq] at inc
  have find (k : Vertex) (e : edge q k (center u) = true) :
      ∃ r < 4, neighbor u r = k :=
    (labels_ok _ _ k).mp (incl inc _ ((parent_adj hq _ _).trans ((edge_sym q _ _).trans e)))
  have avoid : shade q i j (hint u 0) (hint u 1) = true := by
    obtain ⟨s,hs,rfl⟩ := find i corn.2.1
    obtain ⟨t,ht,rfl⟩ := find j corn.2.2.1
    rcases lt_trichotomy s t with l|rfl|r
    · exact at_pair h l ht (eligible_ok hq hsat first ij corn.2.2.2.1 corn.2.2.2.2)
    · exact (distinct ij rfl).elim
    · rw [flip]
      exact at_pair h r hs (eligible_ok hq hsat first ((edge_sym q _ _).trans ij)
        corn.2.2.2.2 corn.2.2.2.1)
  obtain ⟨x,y,d⟩ := shade_ok hq avoid
  exact blocks free hn ij corn source x y d cap best

end T22.Split.Sharing

namespace T22.Split.Three
open Layers CAP CAP.Enum Finset T22.Rank.Labels
open Stars (center labels marked marked_mem pop_marked Selected First labels_ok)
open CompactShare (block maskOf cargo)
open Sharing (tasks tasks_ok four_ok checked_three)

def inspect (dst : Flat) (n q u : ℕ) :=
  let len := Nat.land u 31
  let p := cargo u
  Nat.beq (parent q (vertex n)) 0 &&
    use (maskOf u) fun m => use (Nat.add (Nat.succ n) (population m)) fun count =>
      Nat.ble 25 count && allBelow (fun k =>
        use (block u k) (tasks dst q n m p (Nat.ble 26 count))) len

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => use (a.row j) (fun q => inspect b n q z) && test a b n (Nat.succ j) h l

variable {n q u : ℕ} {a b dst : Flat} {lo hi mid : ℕ}

theorem inspect_ok (hq : layout q = true) (hn : n < 22)
    (t : inspect dst n q u = true) : Three.Covers n q (fun g => g ∈ dst.list) := by
  simp only [inspect,use_eq,Bool.and_eq_true,Nat.add_eq] at t
  have free : Vacant q n := fun j =>
    (edge_sym q _ _).trans ((Stars.parent_adj hq _ _).symm.trans (by rw [Nat.beq_eq.mp t.1];simp))
  let m := maskOf u
  let len := Nat.land u 31
  let p := cargo u
  let sat := Nat.ble 26 (n + 1 + population m)
  have eq : (marked m).card+(n+1) = n+1+population m := by rw [pop_marked,add_comm]
  have find (i) (hi : i ∈ marked m) :
      ∃ z, center z = i ∧ tasks dst q n m p sat z = true :=
    let ⟨k,hk,e⟩ := (labels_ok _ _ i).mp (marked_mem.mp hi)
    ⟨_,e,(allBelow_iff _ _).mp t.2.2 k hk⟩
  have s : Selected (edge q) (marked m) := fun i hi =>
    let ⟨_,e,f⟩ := find i hi
    e ▸ four_ok hq f
  have count : 25 ≤ (marked m).card+(n+1) := eq.symm ▸ Nat.ble_eq.mp t.2.1
  have sat_ok : sat = true → 26 ≤ (marked m).card+(n+1) :=
    fun h => (Nat.ble_eq.mp h).trans_eq eq.symm
  apply Sweep.covers _ hn free s count
  intro _pair x y i j first
  obtain ⟨z,rfl,w⟩ := find x first.1
  rcases tasks_ok w with done|ordinary
  · exact fun e c b cap => False.elim (checked_three hq hn free sat_ok done first e c b cap)
  · exact fun e c => Stars.tasks_three hq hn free sat_ok ordinary first e c

theorem check {xs} (hn : n < 22) (ok : test a b n lo hi xs = true) : Slice a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    rw [use_eq] at h
    exact fun j jl ju => if e : lo = j then
      e ▸ inspect_ok (decorated_layout (a.key lo)) hn h
      else ih t j (by omega) ju

end T22.Split.Three
#print axioms T22.Split.Three.check
