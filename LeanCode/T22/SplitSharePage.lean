import T22.SplitShareTest

/-! The rectangle may be empty, share one strict contraction test,
or use ordinary single-edge replies. Every branch validates its own
preconditions directly from the source word. -/
noncomputable section
namespace T22.Split.Sharing
open Layers CAP CAP.Enum Finset T22.Rank.Labels
open Stars (center labels marked marked_mem pop_marked Selected First Sweep Slice labels_ok)
open Rect (cargo maskOf block)

def tasks (dst : Flat) (q n m p : ℕ) (sat : Bool) (u : ℕ) :=
  if Nat.beq (Nat.shiftRight u 185) 4294967295 then checked q m u sat
  else Rect.tasks dst q n m p sat u

theorem tasks_ok {dst q n m p sat u} (h : tasks dst q n m p sat u = true) :
    checked q m u sat = true ∨ Stars.tasks dst q n m p sat u = true := by
  unfold tasks at h
  split at h
  · exact .inl h
  · exact .inr (Rect.tasks_ok h)

theorem four_ok {dst q n m p sat u} (hq : layout q = true)
    (h : tasks dst q n m p sat u = true) : (hood (edge q) (center u)).card = 4 := by
  rcases tasks_ok h with ok | ok
  · simp only [checked,Bool.and_eq_true] at ok
    rw [← parent_eq hq,← pop_degree]
    exact Nat.beq_eq.mp ok.1.1.1.1
  · exact Stars.tasks_four hq ok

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

end T22.Split.Sharing
#print axioms T22.Split.Sharing.check
