import T22.PriceTrim
import T22.ParamForestLedger

/-! An explicit conditional tree has a fixed leaf count. Each leaf
only asks for a packed proposal and Boolean tests on the exact history
of its root-to-leaf path. Both children of every split are required. -/
noncomputable section
namespace T22.Price.Trees
open CAP CAP.Enum
open Chart Chart.Forest
open Rank.Labels

structure Data where
  estimate : Detail
  labels : ℕ
  box : Limits
  steps : List Deduction

def Data.check (q : ℕ) (P : History) (d : Data) :=
  History.validates q d.box d.steps P && paid q d.box d.estimate d.labels &&
    accepts q d.box d.estimate

inductive Tree where
  | terminal
  | mark (i j : Vertex) (pos neg : Tree)
  | product (i j : Vertex) (c : ℕ) (lower upper : Tree)

def Tree.length : Tree → ℕ
  | .terminal => 1
  | .mark _ _ a b => a.length+b.length
  | .product _ _ _ a b => a.length+b.length

def Tree.verify (q : ℕ) (d : ℕ → Data) : Tree → History → ℕ → Bool
  | .terminal,P,m => (d m).check q P
  | .mark i j a b,P,m =>
    a.verify q d (P.pin i j true) m && b.verify q d (P.pin i j false) (m+a.length)
  | .product i j c a b,P,m =>
    a.verify q d (P.bound i j c false) m && b.verify q d (P.bound i j c true) (m+a.length)

variable {q : ℕ} {P : History}

theorem Data.good {d : Data} (h : d.check q P = true) : Good q P :=
  let ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  let ⟨u,v⟩ := Bool.and_eq_true_iff.mp x
  have hq := Outer.graph (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp v).1).1).2
  fun _ hd => accept (History.closure hq hd d.steps u) v y

theorem Tree.good {d : ℕ → Data} (t : Tree) (P : History) (m : ℕ)
    (h : t.verify q d P m = true) : Good q P := by
  induction t generalizing P m with
  | terminal => exact Data.good (d := d m) h
  | mark i j a b l r =>
    rw [verify,Bool.and_eq_true] at h
    exact flag i j (l _ _ h.1) (r _ _ h.2)
  | product i j c a b l r =>
    rw [verify,Bool.and_eq_true] at h
    exact cut i j c (l _ _ h.1) (r _ _ h.2)

abbrev Bank := List (ℕ × Tree)

def Covered (xs : Bank) (src dst : ℕ) :=
  allBelow (fun i => !src.testBit i || dst.testBit i ||
    xs.any (fun x => Nat.beq x.1 i)) Census.weak.size

def Entries (xs : Bank) : ℕ := (xs.map fun x => x.2.length).sum

def Due (xs : Bank) (k : ℕ) :=
  ∀ i t, (i,t) ∈ xs → k ≤ i →
    ∃ d : ℕ → Data, t.verify (Census.weak.row i) d History.start 0 = true

def Window (src dst a b : ℕ) :=
  ∀ i, a ≤ i → i < b → src.testBit i = true → dst.testBit i = false →
    Trim.Live (Census.weak.row i) → Cell.Closed (Census.weak.row i) Cell.start

variable {a b c src dst : ℕ}

theorem past (h : Ledger.Window src dst a b) : Window src dst a b :=
  fun i l u x y _ => h i l u x y

theorem join (x : Window src dst a b) (y : Window src dst b c) : Window src dst a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

theorem close {xs : Bank} (hc : Covered xs src dst = true) (h : Due xs b) :
    Window src dst b Census.weak.size :=
  fun i hi hj ha hb _ =>
    have v := (allBelow_iff _ _).mp hc i hj
    by
      simp only [ha,hb,Bool.not_true,Bool.false_or,List.any_eq_true,Nat.beq_eq] at v
      obtain ⟨⟨n,t⟩,ht,eq⟩ := v
      change n = i at eq
      subst n
      obtain ⟨d,hh⟩ := h _ _ ht hi
      exact Good.done (t.good _ _ hh)

end T22.Price.Trees
#print axioms T22.Price.Trees.close
