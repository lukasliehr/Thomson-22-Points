import T22.RankTiltBank
import T22.RankRoll
import T22.RankTicketWords

/-! Compressed verifier for the shifted rank bound. One record contains
22 vertex labels, 231 support indices and 462 signed factor entries. -/
noncomputable section
namespace T22.Rank.Direct.Tilted
open CAP CAP.Enum Finset Fast
open scoped RealInnerProductSpace
set_option exponentiation.threshold 20000

def choose (labels i : ℕ) := Nat.land (Nat.shiftRight labels (Nat.mul 2 i)) 3
def assign (g labels : ℕ) (i : Label) := 4*(degree g i-4) + choose labels i

def desc (g labels : ℕ) (i j : Label) : Kind :=
  let v := kind g i j
  if degree g i ≤ degree g j then ⟨v,choose labels i,choose labels j⟩
    else ⟨v,choose labels j,choose labels i⟩

def address (g labels i j : ℕ) :=
  let tag := Reverse.kind g i j
  let a := choose labels i
  let b := choose labels j
  if Nat.ble (Reverse.pop (Wide.neigh g i)) (Reverse.pop (Wide.neigh g j))
  then location tag a b else location tag b a

def permitted (g : ℕ) :=
  allBelow (fun j => allBelow (fun i => present (Reverse.kind g i j)) j) 22

def hint (h i j : ℕ) := Nat.land (Nat.shiftRight h (Nat.mul 7 (addr i j))) 127

def price (r : Ticket) (labels : ℕ) (i j : Label) :=
  Bank.bid (value r.factor i j) (slot 144 (select (loc (desc r.graph labels i j)))
    (hint r.hint i j))

def cost (r : Ticket) (labels : ℕ) (i j : ℕ) :=
  frcN (address r.graph labels i j) fun k =>
    Reverse.offer (Reverse.read r i j) (Nat.land (Nat.shiftRight (select k)
      (Nat.mul 144 (hint r.hint i j))) (mask 144))

def income (r : Ticket) (labels : ℕ) := addUp (fun j => addUp (fun i => cost r labels i j) j) 22
def paid (r : Ticket) (labels : ℕ) (i j : Label) := ((price r labels i j:ℝ) - Bank.offset) / 2^38
def revenue (r : Ticket) (labels : ℕ) := Nat.add (income r labels) (Nat.shiftLeft (Reverse.diag r) 14)

def charges := Nat.add 11953486753463 (Nat.add (Nat.mul 231 Bank.offset)
    (Nat.add (Nat.shiftLeft (Nat.mul 22 Bin.biasZ) 14) (Nat.shiftLeft 22 37)))

def margin (p a b d : ℕ) :=
  let h := Nat.sub target (Nat.add a b)
  Nat.ble (Nat.add a b) target &&
    Nat.blt (Nat.add (Nat.mul 6144 charges) (correction a b d))
      (Nat.add (Nat.mul 6144 p) (Nat.mul h h))

def check (r : Ticket) (labels : ℕ) :=
  Nat.blt r.graph (Nat.shiftLeft 1 234) && (Nat.blt r.factor (Nat.shiftLeft 1 16632) &&
    (valid r.factor && (permitted r.graph &&
      margin (revenue r labels) (first r.factor 0) (first r.factor 1) (cross r.factor))))

def ticket (g w : ℕ) : Ticket :=
  ⟨g,Second.expand (Nat.shiftRight w 1661),slot 1617 (Nat.shiftRight w 44) 0⟩

def accept (g w : ℕ) := check (ticket g w) (Nat.land w (mask 44))

theorem choose_lt (l i : ℕ) : choose l i < 4 := slot_lt 2 l i

theorem address_eq {g : ℕ} (hg : g < 2^234) (l : ℕ) (i j : Label) (ij : i < j) :
    address g l i j = loc (desc g l i j) := by
  have pop (x : ℕ) : Reverse.pop x = count x := rfl
  simp only [address, desc, Reverse.kind_eq, Wide.classify_eq hg i j ij,
    pop, Wide.neigh_eq hg i, Wide.neigh_eq hg j, deg_eq, Nat.ble_eq]
  split <;> rfl

theorem permitted_pair {g : ℕ} (hg : g < 2^234) (hv : permitted g = true)
    (i j : Label) (ij : i < j) : present (kind g i j).key = true :=
  have ht := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp hv _ j.isLt) i ij
  by simpa only [Reverse.kind_eq, Wide.classify_eq hg i j ij, kind_key] using! ht

variable {r : Ticket}

theorem cost_eq (l : ℕ) (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) (i j : Label) (ij : i < j) :
    cost r l i j = price r l i j :=
  have hf (x : ℕ) (f : ℕ → ℕ) : frcN x f = f x := rfl
  by simpa only [cost,hf,address_eq hg l i j ij,price,
         Reverse.offer_eq,Reverse.read_eq hv hx i.isLt j.isLt,Row.digit_eq hv hx i.isLt j.isLt]
    using! Row.bid_eq (slot_lt 144 (select (loc (desc r.graph l i j))) (hint r.hint i j))
      (value_lt hv i j)

theorem income_eq (l : ℕ) (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) :
    (income r l:ℝ) = pairs (fun i j => (price r l i j:ℝ)) := by
  simp only [income,addUp_eq,pairs,Nat.cast_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  exact sum_bij (fun i _ => Fin.castLE j.isLt.le i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun i _ k _ h => Fin.ext (congrArg (fun a : Fin 22 => a.val) h))
    (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩)
    (fun i _ => congrArg Nat.cast (cost_eq l hv hx hg (Fin.castLE j.isLt.le i) j i.isLt))

theorem charge_total (l : ℕ) (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) :
    pairs (paid r l) = ((income r l:ℝ) - 231*Bank.offset) / 2^38 := by
  rw [income_eq l hv hx hg, ← TripleSum.pairs_constant]
  simp only [paid,pairs,←sum_sub_distrib,sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    if h : i < j then by simp [h] else by simp [h]

theorem decode {l : ℕ} (h : check r l = true) :
    valid r.factor = true ∧ r.factor < 2^(w*462) ∧ r.graph < 2^234 ∧
    permitted r.graph = true ∧
    margin (revenue r l) (first r.factor 0) (first r.factor 1) (cross r.factor) = true :=
  let ⟨hg,h1⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hx,h2⟩ := Bool.and_eq_true_iff.mp h1
  let ⟨hv,h3⟩ := Bool.and_eq_true_iff.mp h2
  ⟨hv,(Nat.blt_eq.mp hx).trans_eq (Nat.one_shiftLeft _),
      (Nat.blt_eq.mp hg).trans_eq (Nat.one_shiftLeft _),Bool.and_eq_true_iff.mp h3⟩

end T22.Rank.Direct.Tilted
