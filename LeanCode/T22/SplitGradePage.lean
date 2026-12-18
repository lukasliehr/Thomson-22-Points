import T22.SplitGradeTry

/-! The first word field enumerates any chosen high-degree labels.
Only verified labels are used for the early mask. The rest of the
record uses the compact shared contraction checker. -/
noncomputable section
namespace T22.Split.Refined
open Layers CAP CAP.Enum Rank.Labels
open Stars (center labels marked labels_ok pop_marked marked_mem parent_adj Selected)
open CompactShare (cargo maskOf block)

def amount (w : ℕ) := Nat.land w 31
def high (w i : ℕ) := vertex (val w (Nat.succ i))
def reserved (w : ℕ) := labels (high w) (amount w)
def rest (w : ℕ) := Nat.shiftRight w (Nat.mul 5 (Nat.succ (amount w)))

def top (q w : ℕ) :=
  allBelow (fun k => Nat.ble 7 (population (parent q (high w k)))) (amount w)

def run (dst : Flat) (n q w u : ℕ) :=
  let len := Nat.land u 31
  use (maskOf u) fun m =>
  Nat.ble 25 (Nat.add (Nat.succ n) (population m)) &&
    use (banned n m (reserved w)) fun t =>
      use (cargo u) fun p =>
        allBelow (fun k => use (block u k) (checkMark dst q n m t p)) len

def inspect (dst : Flat) (n q w : ℕ) :=
  Nat.beq (parent q (vertex n)) 0 && top q w && use (rest w) (run dst n q w)

def Slice (a b : Flat) (n lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → Three.Covers n (a.row j) (EligibleTarget (n+1) b)

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => use (a.row j) (fun q => inspect b n q z) && test a b n (Nat.succ j) h l

variable {n q w u : ℕ} {a b dst : Flat} {lo hi mid : ℕ}

theorem valid_top (hq : layout q = true) (h : top q w = true) :
    Reserved 7 q (reserved w) := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (labels_ok _ _ _).mp hk
  have d := Nat.ble_eq.mp ((allBelow_iff _ _).mp h i hi)
  simpa only [pop_degree,parent_eq hq] using d

theorem run_ok (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (res : Reserved 7 q (reserved w)) (t : run dst n q w u = true) :
    Three.Covers n q (EligibleTarget (n+1) dst) := by
  simp only [run,use_eq,Bool.and_eq_true,Nat.add_eq] at t
  let m := maskOf u
  let y := banned n m (reserved w)
  have eq : (marked m).card+(n+1) = n+1+population m := by rw [pop_marked,add_comm]
  have find (i) (hi : i ∈ marked m) :
      ∃ z, center z = i ∧ checkMark dst q n m y (cargo u) z = true :=
    let ⟨k,hk,e⟩ := (labels_ok _ _ i).mp (marked_mem.mp hi)
    ⟨_,e,(allBelow_iff _ _).mp t.2 k hk⟩
  have s : Selected (edge q) (marked m) := fun i hi =>
    let ⟨_,e,f⟩ := find i hi
    e ▸ (head_ok hq f).1
  have count : 25 ≤ (marked m).card+(n+1) := eq.symm ▸ Nat.ble_eq.mp t.1
  apply Three.Sweep.covers _ hn free s count
  intro _pair x b i j first
  obtain ⟨z,rfl,h⟩ := find x first.1
  exact fun e c => all_edges hq hn free res h first e c

theorem inspect_ok (hq : layout q = true) (hn : n < 22)
    (h : inspect dst n q w = true) :
    Three.Covers n q (EligibleTarget (n+1) dst) := by
  simp only [inspect,use_eq,Bool.and_eq_true] at h
  have free : Vacant q n := fun j =>
    (edge_sym q _ _).trans ((parent_adj hq _ _).symm.trans (by rw [Nat.beq_eq.mp h.1.1];simp))
  exact run_ok hq hn free (valid_top hq h.1.2) h.2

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

theorem Slice.join (h : Slice a b n lo mid) (k : Slice a b n mid hi) :
    Slice a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

theorem Slice.next (h : Slice a b n 0 a.size) (hn : n < 22)
    (next : Restrict.Visits 3 0 (n+1) b.list) : Restrict.Visits 3 0 n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ fun _ => Restrict.Tree.go hn _ (.inr (h j (Nat.zero_le _) (List.mem_range.mp hj)))
      (fun t ht lim => next t (ht.resolve_right (fun bad => bad lim)) lim)

end T22.Split.Refined
#print axioms T22.Split.Refined.Slice.next
