import T22.SplitBoostGate

/-! Compact direct checks with a charged shift in the marker count.
The actual fresh label remains n at all orders. -/
noncomputable section
namespace T22.Split.Boost
open Layers CAP CAP.Enum Rank.Labels
open Stars (center labels marked labels_ok pop_marked marked_mem parent_adj Selected)
open CompactShare (cargo maskOf block)
open Refined (checkMark banned top valid_top reserved rest)

def run (dst : Flat) (n q w u : ℕ) :=
  let len := Nat.land u 31
  use (maskOf u) fun m => use (population m) fun many =>
  use (reserved w) fun r =>
    let v := Nat.add n (boost r)
    Nat.ble 3 many && Nat.ble 25 (Nat.add (Nat.succ v) many) &&
    use (banned v m r) fun t =>
      use (cargo u) fun p =>
        allBelow (fun k => use (block u k) (checkMark dst q n m t p)) len

def inspect (dst : Flat) (n q w : ℕ) :=
  Nat.beq (parent q (vertex n)) 0 && top q w && use (rest w) (run dst n q w)

def Slice (a b : Flat) (n lo hi : ℕ) : Prop :=
  ∀ j, lo ≤ j → j < hi → Restrict.Bounds 3 0 n (edge (a.row j)) →
    Three.Covers n (a.row j) (Target (n+1) b)

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => use (a.row j) (fun q => inspect b n q z) && test a b n (Nat.succ j) h l

variable {n q w u : ℕ} {a b dst : Flat} {lo hi mid : ℕ}

theorem run_ok (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (res : Refined.Reserved 7 q (reserved w)) (lim : Restrict.Bounds 3 0 n (edge q))
    (t : run dst n q w u = true) : Three.Covers n q (Target (n+1) dst) := by
  simp only [run,use_eq,Bool.and_eq_true,Nat.add_eq] at t
  let m := maskOf u
  let y := banned (n + boost (reserved w)) m (reserved w)
  have eq : (marked m).card+(n+boost (reserved w)+1) =
      n+boost (reserved w)+1+population m := by rw [pop_marked,add_comm]
  have find (i) (hi : i ∈ marked m) :
      ∃ z, center z = i ∧ checkMark dst q n m y (cargo u) z = true :=
    let ⟨k,hk,e⟩ := (labels_ok _ _ i).mp (marked_mem.mp hi)
    ⟨_,e,(allBelow_iff _ _).mp t.2 k hk⟩
  have s : 3 ≤ (marked m).card := (Nat.ble_eq.mp t.1.1).trans_eq (pop_marked m)
  have count : 25 ≤ (marked m).card+(n+boost (reserved w)+1) :=
    eq.symm ▸ Nat.ble_eq.mp t.1.2
  exact cover hq hn free res lim count s find

theorem inspect_ok (hq : layout q = true) (hn : n < 22)
    (h : inspect dst n q w = true) (lim : Restrict.Bounds 3 0 n (edge q)) :
    Three.Covers n q (Target (n+1) dst) := by
  simp only [inspect,use_eq,Bool.and_eq_true] at h
  have free : Vacant q n := fun j =>
    (edge_sym q _ _).trans ((parent_adj hq _ _).symm.trans (by rw [Nat.beq_eq.mp h.1.1];simp))
  exact run_ok hq hn free (valid_top hq h.1.2) lim h.2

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
    (next : Joint.Visits 3 (n+1) b.list) : Joint.Visits 3 n a.list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ fun cap _ => Joint.Tree.go hn _ (.inr (h j (Nat.zero_le _) (List.mem_range.mp hj) cap))
      (fun t ht c l => next t ((ht.resolve_right (fun bad => bad l)).resolve_right (fun bad => bad c)) c l)

end T22.Split.Boost
#print axioms T22.Split.Boost.Slice.next
