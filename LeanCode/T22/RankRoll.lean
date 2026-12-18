import T22.RankSwap

/-! A comparison equivalent to Direct.Row.check. The calls using the
same reversed columns can share a single evaluated natural number. -/
noncomputable section
namespace T22.Rank.Direct.Reverse
open Fast CAP CAP.PSD Finset
set_option exponentiation.threshold 20000

def read (r : Ticket) (i j : ℕ) :=
  Nat.land (Nat.shiftRight (spread r.factor j) (Nat.mul 756 i)) 4294967295

def index (h i j : ℕ) :=
  Nat.land (Nat.shiftRight h (Nat.mul 10 (addr i j))) 1023

def pop (x : ℕ) := Nat.land (Nat.shiftRight (Nat.mul x (ones 8 22)) 168) 255
def kind (g i j : ℕ) :=
  let a := pop (Wide.neigh g i)
  let b := pop (Wide.neigh g j)
  let e := Nat.land 1 (Nat.shiftRight g (Wide.pos i j))
  let c := pop (Nat.land (Wide.neigh g i) (Wide.neigh g j))
  Nat.add (Nat.add (Nat.add (Nat.mul 1024 e) (Nat.mul 128 (Nat.sub (min a b) 4)))
    (Nat.mul 16 (Nat.sub (max a b) 4))) c

def offer (s m : ℕ) :=
  Nat.sub
    (Nat.add (Nat.shiftRight m 81) (Nat.mul (Nat.land (Nat.shiftRight m 64) 131071) s))
    (Nat.add (Nat.shiftLeft s 15) (Nat.shiftLeft (Nat.add (Nat.sub (Nat.land m 4294967295) s)
      (Nat.sub s (Nat.land (Nat.shiftRight m 32) 4294967295))) 64))

def cost (r : Ticket) (i j : ℕ) :=
  frcN (kind r.graph i j) fun k =>
    offer (read r i j) (Nat.land (Nat.shiftRight (Bank.select k)
      (Nat.mul 144 (index r.hint i j))) (mask 144))
def income (r : Ticket) := addUp (fun j => addUp (fun i => cost r i j) j) 22
def diag (r : Ticket) := addUp (fun i => slot Row.stride (spread r.factor i) i) 22

def check (r : Ticket) :=
  let p := Nat.add (income r) (Nat.shiftLeft (diag r) 14)
  Nat.blt r.graph (Nat.shiftLeft 1 234) && (Nat.blt r.factor (Nat.shiftLeft 1 16632) &&
    (valid r.factor && enough p (first r.factor 0) (first r.factor 1) (cross r.factor)))

theorem kind_eq (g i j : ℕ) : kind g i j = Wide.classify g i j := rfl
theorem index_eq (x i j : ℕ) : index x i j = slot 10 x (addr i j) := rfl

private theorem slot0 (m k : ℕ) : slot k m 0 = m &&& mask k := by
  change (m >>> (k*0)) &&& mask k = _
  rw [mul_zero, Nat.shiftRight_eq_div_pow,pow_zero,Nat.div_one]

theorem offer_eq (s m : ℕ) : offer s m = Row.bid s m := by
  unfold Row.bid Bank.slope Bank.low
  rw [slot0,slot0]
  rfl

variable {r : Ticket}
theorem read_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    {i j : ℕ} (hi : i < 22) (hj : j < 22) :
    read r i j = slot Row.stride (Row.spread r.factor j) i :=
  have he := Row.digit_eq hv hx hi hj
  have hl : slot Row.stride (Row.spread r.factor j) i < 2^32 :=
    he.trans_lt (code_lt (row_ok hv hi) (good_flip (row_ok hv hj)) (by decide) (by decide))
  have hs (x : ℕ) (h : x &&& mask 756 < 2^32) : x &&& mask 32 = x &&& mask 756 := by
    simp only [mask_eq,Nat.and_two_pow_sub_one_eq_mod] at h ⊢
    exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow (2:ℕ) (show 32 ≤ 756 by decide))).symm.trans
      (Nat.mod_eq_of_lt h)
  by rw [read, spread_eq hv hj]; exact hs _ hl

theorem cost_eq (hv : valid r.factor = true) (hx : r.factor < 2^(w*462))
    {i j : ℕ} (hi : i < 22) (hj : j < 22) : cost r i j = Row.cost r i j := by
  have f (a : ℕ) (g : ℕ → ℕ) : frcN a g = g a := rfl
  simp only [cost, Row.cost, f, kind_eq, offer_eq, read_eq hv hx hi hj, index_eq]
  rfl

theorem to_row (h : check r = true) : Row.check r = true :=
  have h' : Nat.blt r.graph (Nat.shiftLeft 1 234) = true ∧
      Nat.blt r.factor (Nat.shiftLeft 1 16632) = true ∧ valid r.factor = true ∧
      enough (Nat.add (income r) (Nat.shiftLeft (diag r) 14)) (first r.factor 0)
        (first r.factor 1) (cross r.factor) = true := by
    simpa only [check,Bool.and_eq_true] using h
  have hv := h'.2.2.1
  have hx : r.factor < 2^(w*462) := (Nat.blt_eq.mp h'.2.1).trans_eq (Nat.one_shiftLeft _)
  have he : income r = Row.income r := by
    simp only [income, Row.income, addUp_eq]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ =>
      cost_eq hv hx (i.isLt.trans j.isLt) j.isLt
  have hd : diag r = Row.diag r := by
    simp only [diag,Row.diag, addUp_eq]
    exact sum_congr rfl fun i _ => congrArg (fun a => slot Row.stride a i.val) (spread_eq hv i.isLt)
  by simpa only [Row.check,Bool.and_eq_true,he,hd] using! h'

end T22.Rank.Direct.Reverse
