import T22.PoolSweepCheck
import T22.RankTicketPrice

/-! On the complete-contact branch retain the original split slots.
The same compact degree check handles unlisted rows. A listed row
has a matching reference, an exact fullLeft address, or a checked
rank certificate for the full-contact interval. -/
noncomputable section
namespace T22.Census.Thin
open CAP CAP.Enum Rank.Direct.Second Sweep
set_option maxHeartbeats 1000000
set_option Elab.async false
def reasonOK (q t : ℕ) :=
  if Nat.beq t 0 then Nat.beq q (split.row 63626)
  else if Nat.blt (Nat.sub t 1) fullLeft.size then Nat.beq (fullLeft.row (Nat.sub t 1)) q
  else pass .full q t

def checkPage (w : ℕ) (xs : List (ℕ × ℕ)) :=
  Nat.beq (Nat.lor (deny w) (listed xs)) grid &&
    allList (fun e => frcN (row w e.1) (fun q => reasonOK q e.2)) xs

def Accepted (q : ℕ) := q = split.row 63626 ∨ fullLeft.has q ∨ ∃ t, pass .full q t = true
def Window (a b : ℕ) := ∀ i, a ≤ i → i < b → ∀ j < slots,
  let q := row (split.blocks.getD i 0) j
  Rank.ValidCounts q → Price.MeshGate.Eligible 3 q → Accepted q
def check : ℕ → List (List (ℕ × ℕ)) → Bool
  | _, [] => true
  | i, d::rest => (frcN (split.blocks.getD i 0) fun w => checkPage w d) &&
    check (Nat.succ i) rest

variable {i j w n lo hi : ℕ}
theorem reason_ok {t : ℕ} (h : reasonOK w t = true) : Accepted w := by
  unfold reasonOK at h
  split at h
  · exact .inl (Nat.beq_eq.mp h)
  · split at h
    · exact .inr (.inl ⟨Nat.sub t 1,Nat.blt_eq.mp (by assumption),Nat.beq_eq.mp h⟩)
    · exact .inr (.inr ⟨t,h⟩)

theorem record {xs : List (ℕ × ℕ)} (h : checkPage w xs = true) (hj : j < slots)
    (v : Rank.ValidCounts (row w j)) (e : Price.MeshGate.Eligible 3 (row w j)) :
    Accepted (row w j) := by
  have ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hr := deny_live w j hj v e
  have hz : row grid j = 1 := by rw [row,grid_eq,pack,slot_packSum _ _ _ (by intros;decide) _ hj]
  have hn := congrArg (fun x : ℕ => Nat.testBit x (234*j)) (Nat.beq_eq.mp h1)
  change (Nat.lor (deny w) (listed xs)).testBit (234*j) = grid.testBit (234*j) at hn
  rw [Nat.lor_eq,Nat.testBit_or,←bit (deny w),←bit grid,hr,hz,
    show Nat.testBit 0 0 = false from rfl,Bool.false_or,show Nat.testBit 1 0 = true from rfl] at hn
  obtain ⟨t,ht⟩ := found hn
  exact reason_ok (t:=t) ((allList_iff _ _).mp h2 (j,t) ht)

theorem proved {data : List (List (ℕ × ℕ))} (h : check i data = true) :
    Window i (i + data.length) := by
  induction data generalizing i with
  | nil => intro j hj hk;simp at hk;omega
  | cons d rest ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    intro k hk hi
    by_cases he : k=i
    · subst k
      exact fun _ hj => record (w:=split.blocks.getD i 0) (xs:=d) a hj
    · exact ih b k (by omega) (by simp at hi;omega)

theorem join (a : Window lo n) (b : Window n hi) : Window lo hi :=
  fun k l u => (lt_or_ge k n).elim (a k l) fun e => b k e u

theorem finish (h : Window 0 ((split.size+1023)/1024))
    {Y : Config} {q : ℕ} (v : State Y q) (hf : Full Y q)
    (nc : Drawing.NoCross Y 0.470)
    (eligible : Price.MeshGate.Eligible 3 q) (g : split.has q)
    (ne : q ≠ split.row 63626) : fullLeft.has q :=
  let ⟨k,hk,e⟩ := g
  have ht := h (k/1024) (Nat.zero_le _) (by omega) (k%1024) (Nat.mod_lt _ (by decide))
  have eq : q = row (split.blocks.getD (k/1024) 0) (k%1024) := by
    rw [←e,Stream.row,row,slot,Nat.mul_eq,mask_eq]
  have a : Accepted q := eq.symm ▸ ht (eq ▸ v.toValidCounts) (eq ▸ eligible)
  (a.resolve_left ne).elim id fun ⟨_,hc⟩ => False.elim (excluded_full v hf nc hc)

#print axioms finish
end T22.Census.Thin
