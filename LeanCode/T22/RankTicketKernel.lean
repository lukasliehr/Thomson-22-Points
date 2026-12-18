import T22.DirectQuick
import T22.RankSecondFit

/-! Second rank pass, integer operator on a whole signed factor and
one 10-bit index per unordered pair. -/
noncomputable section
namespace T22.Rank.Direct.Second
open CAP Fast Finset
set_option exponentiation.threshold 20000

variable (m : Mode)

def price (r : Ticket) (i j : Label) :=
  Bank.bid (value r.factor i j) (slot 144
    (select m (pairType r.graph i j)) (slot 10 r.hint (addr i j)))

def cost (r : Ticket) (i j : ℕ) :=
  frcN (Wide.classify r.graph i j) fun k =>
  frcN (slot Row.stride (Row.spread r.factor j) i) fun z =>
    Row.bid z (slot 144 (select m k) (slot 10 r.hint (addr i j)))

def income (r : Ticket) := addUp (fun j => addUp (fun i => cost m r i j) j) 22
def paid (r : Ticket) (i j : Label) := ((price m r i j:ℝ) - Bank.offset) / 2^38
def revenue (r : Ticket) := Nat.add (income m r) (Nat.shiftLeft (Row.diag r) 14)

def charges := Nat.add 4592655436857 (Nat.add (Nat.mul 231 Bank.offset)
    (Nat.add (Nat.shiftLeft (Nat.mul 22 Bin.biasZ) 14) (Nat.shiftLeft 22 37)))

def margin (p a b d : ℕ) :=
  let h := Nat.sub target (Nat.add a b)
  Nat.ble (Nat.add a b) target &&
    Nat.blt (Nat.add (Nat.mul 6144 charges) (correction a b d))
      (Nat.add (Nat.mul 6144 p) (Nat.mul h h))

def enough (r : Ticket) (bonus : ℕ) :=
  margin (Nat.add (revenue m r) bonus) (first r.factor 0) (first r.factor 1) (cross r.factor)

def check (r : Ticket) (bonus : ℕ) :=
  Nat.blt r.graph (Nat.shiftLeft 1 234) && (Nat.blt r.factor (Nat.shiftLeft 1 16632) &&
    (valid r.factor && enough m r bonus))

variable {r : Ticket}

theorem cost_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) (i j : Label) (ij : i < j) :
    cost m r i j = price m r i j :=
  have hf (x : ℕ) (f : ℕ → ℕ) : frcN x f = f x := rfl
  have hu := value_lt hv i j
  by simpa only [cost,hf,Wide.classify_eq hg i j ij,price,Row.digit_eq hv hx i.isLt j.isLt]
    using! Row.bid_eq (slot_lt 144 (select m (pairType r.graph i j)) (slot 10 r.hint (addr i j))) hu
private theorem restrict (f : Label → ℝ) (j : Label) :
    (∑ k : Fin j.val, f (Fin.castLE j.isLt.le k)) =
      ∑ i : Label, if i < j then f i else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun i _ => Fin.castLE j.isLt.le i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun i _ k _ h => Fin.ext (congrArg (fun a : Fin 22 => a.val) h))
    (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)


theorem income_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) :
    (income m r:ℝ) = pairs (fun i j => (price m r i j:ℝ)) := by
  simp only [income,addUp_eq,pairs,Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← restrict (fun i => (price m r i j:ℝ)) j]
  exact sum_congr rfl fun i _ => congrArg Nat.cast
    (cost_eq m hv hx hg (Fin.castLE j.isLt.le i) j i.isLt)

theorem charge_total (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) :
    pairs (paid m r) = ((income m r:ℝ) - 231*Bank.offset) / 2^38 := by
  rw [income_eq m hv hx hg, ← TripleSum.pairs_constant]
  simp only [paid, pairs, ←sum_sub_distrib, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simp [h] else by simp [h]

theorem decode {bonus : ℕ} (h : check m r bonus = true) :
    valid r.factor = true ∧ r.factor < 2^(w*462) ∧ r.graph < 2^234 ∧ enough m r bonus = true :=
  let ⟨hg,h1⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hx,h2⟩ := Bool.and_eq_true_iff.mp h1
  let ⟨hv,he⟩ := Bool.and_eq_true_iff.mp h2
  ⟨hv,(Nat.blt_eq.mp hx).trans_eq (Nat.one_shiftLeft _),
      (Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _),he⟩

end T22.Rank.Direct.Second
