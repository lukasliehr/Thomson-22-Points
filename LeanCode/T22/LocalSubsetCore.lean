import T22.PoolSweepCheck
import T22.RankTiltResult
import T22.RankTiltEnvelope
import T22.PriceFreshPair

/-! Restricted replay from the original split records to the weak stream.
A selected row must be covered by its exact slot in one of the four checks.
Unselected slots are removed by the certified packed degree filter. -/
noncomputable section
namespace T22.Price.Subset
open Census CAP CAP.Enum
open Rank.Direct.Tilted
open Census.Sweep (row slots deny grid bit deny_live)

inductive Reason where
  | weak (n : ℕ)
  | site (n : ℕ)
  | tilt (n : ℕ)
  | price (w : ℕ) (p : Replay.Payload)

abbrev Item := ℕ × Reason

def Reason.test (g : ℕ) : Reason → Bool
  | .weak i => Nat.blt i Census.weak.size && Nat.beq (Census.weak.row i) g
  | .site i => Site.Fast.passed g i
  | .tilt w => accept g w
  | .price w p => Fresh.quick g p w

def At (q : ℕ) : Prop :=
  ∀ Y : Config, State Y q → Compatible Y q → ¬Full Y q → Census.weak.has q

theorem accepted {g : ℕ} {r : Reason} (h : r.test g = true) : At g := by
  intro Y s c hn
  cases r with
  | weak n =>
    have ⟨i,e⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨n,Nat.blt_eq.mp i,Nat.beq_eq.mp e⟩
  | site n => exact (Site.eliminate s (Site.Fast.sound s.toValidCounts h)).elim
  | tilt w => exact (exclusion envelope h s).elim
  | price w p =>
    have h₀ : Fresh.quick g p w = true := h
    have h₁ : Fresh.first g p w = true := by
      simpa only [Fresh.quick,Fresh.first,RefPairs.allOK_eq] using h₀
    have hp : Settled.test g p w = true :=
      Fresh.replace (q:=g) (p:=p) (w:=w) (x:=Speed.total p) (y:=Simple.allOK g p) h₁
    obtain ⟨v,hv⟩ := Settled.sound hp
    have ht := approved hv
    exact ((screen (admissible_stars s c hn) ht.stars ht.total
      (checked ht.rows s c)).exclude s.minimal.1 |>.not_ge s.bound).elim

def segment (i : ℕ) := Census.split.blocks.getD i 0

def marked : List Item → ℕ
  | [] => 0
  | (j,_)::l => Nat.lor (Nat.shiftLeft 1 (Nat.mul 234 j)) (marked l)

def verify (i : ℕ) (xs : List Item) :=
  frcN (segment i) fun w =>
    allList (fun e => frcN (row w e.1) fun q => e.2.test q) xs

def Covered (i a : ℕ) : Prop :=
  ∀ j, a.testBit (234*j) = true → At (row (segment i) j)

def Block (i : ℕ) : Prop :=
  ∀ j < slots, let q := row (segment i) j
  Rank.ValidCounts q → MeshGate.Eligible 3 q → At q

def Window (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → Block i

variable {i j a b k : ℕ}

theorem locate {xs : List Item} (h : (marked xs).testBit (234*j) = true) :
    ∃ t, (j,t) ∈ xs := by
  induction xs with
  | nil => simp [marked] at h
  | cons p xs ih =>
    rcases p with ⟨u,t⟩
    rw [marked,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · change (1 <<< (234*u) : ℕ).testBit (234*j) = true at h
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
      have eq : j=u := by omega
      exact ⟨t,by simp [eq]⟩
    · obtain ⟨t,ht⟩ := ih h
      exact ⟨t,List.mem_cons_of_mem _ ht⟩

theorem batch {xs : List Item} (h : verify i xs = true) : Covered i (marked xs) := by
  intro j hj
  obtain ⟨t,ht⟩ := locate hj
  exact accepted (r:=t) ((allList_iff _ _).mp h (j,t) ht)

theorem merge (x : Covered i a) (y : Covered i b) : Covered i (Nat.lor a b) := by
  intro j h
  rw [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (x j) (y j)

theorem block (x : Covered i a)
    (h : Nat.beq (Nat.lor (deny (segment i)) a) grid = true) : Block i := by
  intro j hj q v e
  have hz : row grid j = 1 := by
    rw [row,Sweep.grid_eq,Sweep.pack,slot_packSum _ _ _ (by intros;decide) _ hj]
  have hn := congrArg (fun z : ℕ => Nat.testBit z (234*j)) (Nat.beq_eq.mp h)
  change (Nat.lor (deny (segment i)) a).testBit (234*j) = grid.testBit (234*j) at hn
  rw [Nat.lor_eq,Nat.testBit_or,←bit (deny _),←bit grid,deny_live _ _ hj v e,hz,
    show Nat.testBit 0 0 = false from rfl,Bool.false_or,show Nat.testBit 1 0 = true from rfl] at hn
  exact x j hn

theorem single (h : Block i) : Window i (i+1) :=
  fun j hl hu => (show i=j by omega) ▸ h

theorem join (l : Window a i) (r : Window i b) : Window a b :=
  fun j hl hu => (lt_or_ge j i).elim (l j hl) fun h => r j h hu

theorem finish (h : Window 0 ((Census.split.size+1023)/1024))
    {Y : Config} {q : ℕ} (s : State Y q) (c : Compatible Y q)
    (hn : ¬Full Y q) (e : MeshGate.Eligible 3 q) (hm : Census.split.has q) :
    Census.weak.has q :=
  let ⟨i,hi,eq⟩ := hm
  have b := h (i/1024) (Nat.zero_le _) (by omega) (i%1024) (Nat.mod_lt _ (by decide))
  have same : q = row (segment (i/1024)) (i%1024) := by
    rw [←eq,Stream.row,segment,row,slot,Nat.mul_eq,mask_eq]
  have ok : At q := same.symm ▸ b (same ▸ s.toValidCounts) (same ▸ e)
  ok Y s c hn

end T22.Price.Subset
#print axioms T22.Price.Subset.finish
