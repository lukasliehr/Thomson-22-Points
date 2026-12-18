import T22.SplitStarScreen

/-! One compact word per source. Its low five bits give the number
of marked vertices. Each 217-bit marker record contains one vertex,
four neighbors and six short replies. Only actual lookup replies
refer to the final bank of 220-bit tickets. -/
noncomputable section
namespace T22.Split.Stars
open Layers CAP CAP.Enum Finset T22.Rank.Labels

def maskOf (u : ℕ) := labels (fun k => center (block (Nat.shiftRight u 5) k)) (Nat.land u 31)

def inspect (dst : Flat) (n q u : ℕ) :=
  let len := Nat.land u 31
  let p := Nat.shiftRight u (Nat.add 5 (Nat.mul 217 len))
  Nat.beq (parent q (vertex n)) 0 &&
    use (maskOf u) fun m => use (Nat.add n (population m)) fun count =>
      Nat.ble 25 count && allBelow (fun k =>
        use (block (Nat.shiftRight u 5) k) (tasks dst q n m p (Nat.ble 26 count))) len

def Slice (a b : Flat) (n lo hi : ℕ) :=
  ∀ j, lo ≤ j → j < hi → Stars.Covers n (a.row j) (fun g => g ∈ b.list)

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => use (a.row j) (fun q => inspect b n q z) && test a b n (Nat.succ j) h l

variable {n q u : ℕ} {a b dst : Flat} {lo hi mid : ℕ}

theorem inspect_ok (hq : layout q = true) (hn : n < 22)
    (t : inspect dst n q u = true) : Stars.Covers n q (fun g => g ∈ dst.list) := by
  simp only [inspect,use_eq,Bool.and_eq_true,Nat.add_eq] at t
  have free : Vacant q n := fun j =>
    (edge_sym q _ _).trans ((parent_adj hq _ _).symm.trans (by rw [Nat.beq_eq.mp t.1];simp))
  let m := maskOf u
  let len := Nat.land u 31
  let p := Nat.shiftRight u (5+217*len)
  let sat := Nat.ble 26 (n + population m)
  have eq : (marked m).card+n = n+population m := by rw [pop_marked,add_comm]
  have find (i) (hi : i ∈ marked m) :
      ∃ z, center z = i ∧ tasks dst q n m p sat z = true :=
    let ⟨k,hk,e⟩ := (labels_ok _ _ i).mp (marked_mem.mp hi)
    ⟨_,e,(allBelow_iff _ _).mp t.2.2 k hk⟩
  have s : Selected (edge q) (marked m) := fun i hi =>
    let ⟨_,e,f⟩ := find i hi
    e ▸ tasks_four hq f
  have count : 25 ≤ (marked m).card+n := eq.symm ▸ Nat.ble_eq.mp t.2.1
  have sat_ok : sat = true → 26 ≤ (marked m).card+n :=
    fun h => (Nat.ble_eq.mp h).trans_eq eq.symm
  apply Sweep.covers _ hn free s count
  intro _pair x y i j first
  obtain ⟨z,rfl,w⟩ := find x first.1
  exact fun e c => tasks_ok hq hn free sat_ok w first e c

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

theorem Slice.join (h : Slice a b n lo mid) (k : Slice a b n mid hi) : Slice a b n lo hi :=
  fun j jl ju => (lt_or_ge j mid).elim (h j jl) fun e => k j e ju

end T22.Split.Stars
#print axioms T22.Split.Stars.check
