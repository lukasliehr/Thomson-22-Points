import T22.SplitSharePage
/-! Shared contraction words need only five labels. The first
directory indexes the full edge arrays. The second indexes a
deduplicated store of 25-bit contraction witnesses. -/
noncomputable section
namespace T22.Split.CompactShare
open Layers CAP CAP.Enum Finset T22.Rank.Labels
open Stars (center labels marked marked_mem pop_marked Selected First Sweep Slice labels_ok)
open Sharing (tasks tasks_ok four_ok checked_ok)

def header (x k : ℕ) := slot 32 (Nat.shiftRight x 15) k
def packets (x : ℕ) := Nat.shiftRight x (Nat.add 15 (Nat.mul 32 (Nat.land x 31)))
def flags (x : ℕ) := Nat.shiftRight (packets x) (Nat.mul 192 (Nat.land (Nat.shiftRight x 5) 31))
def cargo (x : ℕ) := Nat.shiftRight (flags x) (Nat.mul 25 (Nat.land (Nat.shiftRight x 10) 31))
def block (x k : ℕ) :=
  save (header x k) fun h =>
    let ptr := Nat.shiftRight h 25
    if Nat.beq ptr 0 then Nat.land h 33554431
    else if Nat.blt ptr 64 then Nat.lor (Nat.land h 33554431)
      (Nat.shiftLeft (slot 192 (packets x) (Nat.sub ptr 1)) 25)
    else Nat.lor (Nat.land h 33554431)
      (Nat.lor (Nat.shiftLeft (slot 25 (flags x) (Nat.sub ptr 64)) 25) (Nat.shiftLeft 4294967295 185))

def maskOf (u : ℕ) := labels (fun k => center (block u k)) (Nat.land u 31)
def inspect (dst : Flat) (n q u : ℕ) :=
  let len := Nat.land u 31
  let p := cargo u
  Nat.beq (parent q (vertex n)) 0 &&
    use (maskOf u) fun m => use (Nat.add n (population m)) fun count =>
      Nat.ble 25 count && allBelow (fun k =>
        use (block u k) (tasks dst q n m p (Nat.ble 26 count))) len

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => use (a.row j) (fun q => inspect b n q z) && test a b n (Nat.succ j) h l

variable {n q u : ℕ} {a b dst : Flat} {lo hi mid : ℕ}

theorem inspect_ok (hq : layout q = true) (hn : n < 22)
    (t : inspect dst n q u = true) : Stars.Covers n q (fun g => g ∈ dst.list) := by
  simp only [inspect,use_eq,Bool.and_eq_true,Nat.add_eq] at t
  have free : Vacant q n := fun j =>
    (edge_sym q _ _).trans ((Stars.parent_adj hq _ _).symm.trans (by rw [Nat.beq_eq.mp t.1];simp))
  let m := maskOf u
  let len := Nat.land u 31
  let p := cargo u
  let sat := Nat.ble 26 (n + population m)
  have eq : (marked m).card+n = n+population m := by rw [pop_marked,add_comm]
  have find (i) (hi : i ∈ marked m) :
      ∃ z, center z = i ∧ tasks dst q n m p sat z = true :=
    let ⟨k,hk,e⟩ := (labels_ok _ _ i).mp (marked_mem.mp hi)
    ⟨_,e,(allBelow_iff _ _).mp t.2.2 k hk⟩
  have s : Selected (edge q) (marked m) := fun i hi =>
    let ⟨_,e,f⟩ := find i hi
    e ▸ four_ok hq f
  have count : 25 ≤ (marked m).card+n := eq.symm ▸ Nat.ble_eq.mp t.2.1
  have sat_ok : sat = true → 26 ≤ (marked m).card+n :=
    fun h => (Nat.ble_eq.mp h).trans_eq eq.symm
  apply Sweep.covers _ hn free s count
  intro _pair x y i j first
  obtain ⟨z,rfl,w⟩ := find x first.1
  rcases tasks_ok w with done|ordinary
  · exact fun e c b cap => False.elim (checked_ok hq hn free sat_ok done first e c b cap)
  · exact fun e c => Stars.tasks_ok hq hn free sat_ok ordinary first e c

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

end T22.Split.CompactShare
#print axioms T22.Split.CompactShare.check
