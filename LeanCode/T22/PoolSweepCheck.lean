import T22.PoolSweep
import T22.FirstCore

/-! Carry only the original first-pass witnesses needed after the
degree bound. An omission is legal only when the lane test rules out
the corresponding label or a recorded ticket covers that index. -/
noncomputable section
namespace T22.Census.Sweep
open CAP CAP.Enum Hybrid
set_option maxHeartbeats 900000
set_option Elab.async false
def listed : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (j,_) :: xs => Nat.lor (Nat.shiftLeft 1 (Nat.mul 234 j)) (listed xs)
def good (w : ℕ) (data : List (ℕ × ℕ)) :=
  Nat.beq (Nat.lor (deny w) (listed data)) grid &&
    allList (fun e => frcN (row w e.1) (fun q => Roll.accept q e.2)) data

def At (q : ℕ) := Rank.ValidCounts q → Price.MeshGate.Eligible 3 q → Hybrid.Covered q
def Checked (s : Stream) (i : ℕ) := ∀ j < slots, At (row (s.blocks.getD i 0) j)
def valid (s : Stream) (i : ℕ) (d : List (ℕ × ℕ)) :=
  frcN (s.blocks.getD i 0) fun w => good w d
def Interval (s : Stream) (a b : ℕ) := ∀ i, a ≤ i → i < b → Checked s i
def check (s : Stream) : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | i, d::rest => valid s i d && check s (Nat.succ i) rest
variable {s : Stream} {i j k a b p w : ℕ}
theorem bit (x j : ℕ) : (row x j).testBit 0 = x.testBit (234*j) := by
  simp only [row,slot,Nat.land_eq,Nat.shiftRight_eq,Nat.testBit_and,
    mask_eq,Nat.testBit_two_pow_sub_one,Nat.mul_eq,Nat.testBit_shiftRight,
    Nat.add_zero,show decide ((0:ℕ)<234) = true by decide,Bool.and_true]
theorem found {xs : List (ℕ × ℕ)} (h : (listed xs).testBit (234*j) = true) :
    ∃ t, (j,t) ∈ xs := by
  induction xs with
  | nil => simp [listed] at h
  | cons p xs ih =>
    rcases p with ⟨u,t⟩
    rw [listed,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · change (1 <<< (234*u) : ℕ).testBit (234*j) = true at h
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      have eq : j=u := by omega
      exact ⟨t,by simp [eq]⟩
    · obtain ⟨t,ht⟩ := ih h
      exact ⟨t,List.mem_cons_of_mem _ ht⟩

theorem ticket {xs : List (ℕ × ℕ)} (h : good w xs = true)
    (hj : j < slots) : At (row w j) := by
  intro v e
  have ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hr := deny_live w j hj v e
  have hz : row grid j = 1 := by rw [row,grid_eq,pack,slot_packSum _ _ _ (by intros;decide) _ hj]
  have hn := congrArg (fun x : ℕ => Nat.testBit x (234*j)) (Nat.beq_eq.mp h1)
  change (Nat.lor (deny w) (listed xs)).testBit (234*j) = grid.testBit (234*j) at hn
  rw [Nat.lor_eq,Nat.testBit_or,←bit (deny w),←bit grid,hr,hz,
    show Nat.testBit 0 0 = false from rfl,Bool.false_or,show Nat.testBit 1 0 = true from rfl] at hn
  obtain ⟨t,ht⟩ := found hn
  exact Roll.sound (w:=t) ((allList_iff _ _).mp h2 (j,t) ht) v

theorem proved {data : List (List (ℕ × ℕ))} (h : check s i data = true) :
    Interval s i (i + data.length) := by
  induction data generalizing i with
  | nil => intro j hj hk; simp at hk; omega
  | cons d rest ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    intro k hk hi
    by_cases he : k=i
    · subst k
      exact fun _ hj => ticket (w:=s.blocks.getD i 0) (xs:=d) a hj
    · exact ih b k (by omega) (by simp at hi;omega)

theorem Interval.join (x : Interval s a i) (y : Interval s i b) : Interval s a b :=
  fun k l u => (lt_or_ge k i).elim (x k l) fun h => y k h u
theorem Interval.apply (h : Interval s 0 ((s.size+1023)/1024)) (hi : i < s.size) :
    At (s.row i) := by
  have hb := h (i/1024) (Nat.zero_le _) (by omega) (i%1024) (Nat.mod_lt _ (by decide))
  simpa only [row,slot,Nat.mul_eq,mask_eq,Stream.row] using hb

theorem compact (h : ∀ s ∈ pools, Interval s 0 ((s.size+1023)/1024))
    {Y : Config} {q : ℕ} (v : State Y q) (e : Price.MeshGate.Eligible 3 q)
    (r : afterScalar q) : residual.has q :=
  let ⟨p,hp,k,hk,g⟩ := r
  have t : At q := g ▸ (h p hp).apply hk
  keep (t v.toValidCounts e) v

#print axioms compact
end T22.Census.Sweep
