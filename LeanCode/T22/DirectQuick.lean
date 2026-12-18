import T22.DirectBranch
import T22.DirectResult

/-! One convolution per vertex and one lookup per unordered pair.
The natural number program refines Direct.test. -/
noncomputable section
namespace T22.Rank.Direct.Row
open CAP Fast Finset
set_option exponentiation.threshold 20000

def cost (r : Ticket) (i j : ℕ) :=
  frcN (Wide.classify r.graph i j) fun t =>
  frcN (slot stride (spread r.factor j) i) fun z =>
  frcN (slot 144 (Bank.select t) (slot 10 r.hint (addr i j))) fun m => bid z m

def income (r : Ticket) := addUp (fun j => addUp (fun i => cost r i j) j) 22
def diag (r : Ticket) := addUp (fun i => slot stride (spread r.factor i) i) 22

def check (r : Ticket) :=
  let p := Nat.add (income r) (Nat.shiftLeft (diag r) 14)
  Nat.blt r.graph (Nat.shiftLeft 1 234) && (Nat.blt r.factor (Nat.shiftLeft 1 16632) &&
    (valid r.factor && enough p (first r.factor 0) (first r.factor 1) (cross r.factor)))

variable {r : Ticket}

theorem cost_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    (hg : r.graph < 2^234) (i j : Label) (ij : i < j) :
    cost r i j = price r i j :=
  have hf (x : ℕ) (f : ℕ → ℕ) : frcN x f = f x := rfl
  have hu := value_lt hv i j
  by simpa only [cost,hf,Wide.classify_eq hg i j ij,hint_eq,digit_eq hv hx i.isLt j.isLt]
    using! bid_eq (slot_lt 144 (Bank.select (pairType r.graph i j)) (slot 10 r.hint (addr i j))) hu
private theorem restrict (f : Label → ℕ) (j : Label) :
    (∑ k : Fin j.val, f (Fin.castLE j.isLt.le k)) =
      ∑ i : Label, if i < j then f i else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun i _ => Fin.castLE j.isLt.le i)
    (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
    (fun i _ k _ h => Fin.ext (congrArg (fun a : Fin 22 => a.val) h))
    (fun i hi => ⟨⟨i.val, (mem_filter.mp hi).2⟩,mem_univ _,rfl⟩)
    (fun _ _ => rfl)

theorem income_eq {r : Ticket} (hv : valid r.factor = true) (hx : r.factor < 2^(w*462)) (h : r.graph < 2^234) : income r = prices r := by
  simp only [income,prices,addUp_eq]
  refine sum_congr rfl fun j _ => ?_
  have e (i : Label) :
      Bool.rec (motive := fun _ => ℕ) 0 (price r i j) (Nat.blt i.val j.val) =
        if i < j then price r i j else 0 := by
    by_cases hh : i < j
    · rw [if_pos hh,Nat.blt_eq.mpr hh]
    · rw [if_neg hh,show Nat.blt i.val j.val = false from
        Bool.eq_false_iff.mpr (fun a => hh (Nat.blt_eq.mp a))]
  simp only [e,← restrict (fun i => price r i j) j]
  exact sum_congr rfl fun i _ => cost_eq hv hx h (Fin.castLE j.isLt.le i) j i.isLt


theorem diag_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*462)) :
    diag r = diagonal r.factor := by
  simp only [diag,diagonal,addUp_eq]
  exact sum_congr rfl fun i _ => digit_eq hv hx i.isLt i.isLt

theorem sound (h : check r = true) : test r = true :=
  have hw : Nat.blt r.graph (Nat.shiftLeft 1 234) = true ∧
      Nat.blt r.factor (Nat.shiftLeft 1 16632) = true ∧ valid r.factor = true ∧
      enough (Nat.add (income r) (Nat.shiftLeft (diag r) 14)) (first r.factor 0)
        (first r.factor 1) (cross r.factor) = true :=
    by simpa only [check,Bool.and_eq_true] using h
  have hf := hw.2.2.1
  have hx : r.factor < 2^(w*462) := (Nat.blt_eq.mp hw.2.1).trans_eq (Nat.one_shiftLeft _)
  have hg : r.graph < 2^234 := (Nat.blt_eq.mp hw.1).trans_eq (Nat.one_shiftLeft _)
  Bool.and_eq_true_iff.mpr ⟨hf,by simpa only [income_eq hf hx hg,diag_eq hf hx,revenue]
    using hw.2.2.2⟩

end T22.Rank.Direct.Row
