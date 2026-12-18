import T22.RefSixHeader

/-! A masked column denotes a polynomial. The input can be arbitrary.
Off-simplex digits, high bits and every slot above the last active
one are discarded before the product. -/
noncomputable section
namespace T22.Six
open Finset MvPolynomial
set_option exponentiation.threshold 512
open CAP (mask packSum slot)

theorem bd_sum {B D : ℕ} {f : ℕ → IPoly} :
    ∀ n : ℕ, (∀ i < n, Bd (f i) B D) → Bd (∑ i ∈ range n, f i) (n*B) D
  | 0, _ => by simpa only [sum_range_zero,zero_mul] using
      (Bd.zero.mono le_rfl (Nat.zero_le D))
  | n+1, h => by simpa only [sum_range_succ,Nat.succ_mul] using
      (bd_sum n (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h n (Nat.lt_succ_self n))

namespace Columns

def variableAt (i : ℕ) : IPoly := if i = 0 then 1 else X (Fin.ofNat 6 (i-1))
def term (i : ℕ) : IPoly := variableAt (first i) * variableAt (last i)

theorem variable_bd (i : ℕ) : Bd (variableAt i) 1 (order i) :=
  if h : i = 0 then by simp only [variableAt,order,if_pos h]; exact Bd.one
  else by simp only [variableAt,order,if_neg h]; exact Bd.X _

theorem variable_num (i : ℕ) : ev params (variableAt i) = 2^(480*shift i) :=
  if h : i = 0 then by simp [variableAt,shift,h]
  else by simp only [variableAt,shift,if_neg h,ev,eval_X,kpt,params]

def clip (x : ℕ) := x &&& mask (480*445)
def maskRow (d w x : ℕ) := Nat.land (clip x) (mask w * heads d)
def base (d w : ℕ) := (2^(w-1)) * heads d
def code (d w x : ℕ) : ℤ := (maskRow d w x : ℤ) - base d w

def val (d w x i : ℕ) : ℕ := slot 480 (clip x) i &&& (mask w * indicator d i)
def digit (d w x i : ℕ) : ℤ := (val d w x i : ℤ) - ↑(2^(w-1)*indicator d i)
def part (d w x i : ℕ) : IPoly := C (digit d w x i) * term i
def col (d w x : ℕ) : IPoly := ∑ i ∈ range 445, part d w x i

theorem header {d : ℕ} (hd : d ≤ 2) :
    packSum 480 445 (indicator d) = heads d :=
  CAP.packSum_slot 480 445 _ (heads_lt ⟨d,Nat.lt_succ_of_le hd⟩)

theorem info {d i : ℕ} (hd : d ≤ 2) (hi : i < 445) :
    indicator d i = 0 ∨ indicator d i = 1 ∧ shift (first i) + shift (last i) = i ∧
      order (first i) + order (last i) ≤ d :=
  slots_checked ⟨d,Nat.lt_succ_of_le hd⟩ ⟨i,hi⟩

theorem vals {d w : ℕ} (hd : d ≤ 2) (hu : w ≤ 480) (x : ℕ) :
    packSum 480 445 (val d w x) = maskRow d w x :=
  have hx : clip x < 2^(480*445) := by
    rw [clip,CAP.mask_eq,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hb : mask w < 2^480 :=
    (CAP.mask_eq w).trans_lt ((Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) hu))
  have hi (i) (h : i < 445) : mask w * indicator d i < 2^480 :=
    (info hd h).elim (fun e => by rw [e,mul_zero]; exact Nat.two_pow_pos _)
      (fun e => by rw [e.1,mul_one]; exact hb)
  have he := CAP.packSum_and 480 445 (slot 480 (clip x)) (fun i => mask w * indicator d i)
    (fun i _ => CAP.slot_lt _ _ i) hi
  by simpa only [CAP.packSum_slot _ _ _ hx, CAP.packSum_mul,header hd] using! he.symm

theorem val_zero {d w x i : ℕ} (h : indicator d i = 0) : digit d w x i = 0 := by
  simp [digit,val,h]

theorem val_bd {d w x i : ℕ} (h : indicator d i = 1) (hw : 1 ≤ w) :
    |digit d w x i| ≤ ↑(2^(w-1) : ℕ) :=
  have h₀ : val d w x i ≤ mask w :=
    by simpa only [val,h,mul_one] using (show val d w x i ≤ mask w * indicator d i from Nat.and_le_right)
  have h₁ : mask w = 2^(w-1)*2-1 := by
    rw [CAP.mask_eq,← pow_succ,Nat.sub_add_cancel hw]
  by rw [digit,h,mul_one,abs_le]; omega

theorem part_bd {d w x i : ℕ} (hd : d ≤ 2) (hw : 1 ≤ w) (hi : i < 445) :
    Bd (part d w x i) (2^(w-1)) d :=
  (info hd hi).elim
    (fun h => by rw [part,val_zero h,map_zero,zero_mul]; exact Bd.zero.mono (Nat.zero_le _) (Nat.zero_le _))
    (fun h =>
      have e := (Bd.C (val_bd (x := x) h.1 hw)).mul ((variable_bd (first i)).mul (variable_bd (last i)))
      e.mono (by simp) (by simpa only [zero_add] using h.2.2))

theorem part_num {d w x i : ℕ} (hd : d ≤ 2) (hi : i < 445) :
    ev params (part d w x i) = digit d w x i * 2^(480*i) :=
  (info hd hi).elim (fun h => by simp [part,val_zero h])
    (fun h => by rw [part,map_mul,show ev params (C (digit d w x i)) = _ from eval_C _,
       term,map_mul,variable_num,variable_num,← pow_add,← Nat.mul_add,h.2.1])

theorem col_num {d w : ℕ} (hd : d ≤ 2) (hu : w ≤ 480) (x : ℕ) :
    ev params (col d w x) = code d w x :=
  have h₁ := congrArg (fun n : ℕ => (n:ℤ)) (vals hd hu x)
  have h₂ := congrArg (fun n : ℕ => (n:ℤ))
    ((CAP.packSum_mul 480 445 (2^(w-1)) (indicator d)).trans
      (congrArg (fun t => 2^(w-1) * t) (header hd)))
  have h := congrArg₂ (· - ·) h₁ h₂
  (map_sum _ _ _).trans ((sum_congr rfl (fun i hi => part_num hd (mem_range.mp hi))).trans
    (by simpa only [digit,sub_mul,sum_sub_distrib,packSum,Nat.cast_sum,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,base,code] using! h))

end Columns
end T22.Six
