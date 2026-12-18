import T22.LocalWeakKernel
import T22.LocalAngleBd

/-! The integer recurrence equals the value and partial derivative
of a Chebyshev sum, including both triangular cutoffs. -/
namespace T22.Weak.Model
open T22.Strong.Model CAP CAP.Wsos Finset
noncomputable section

theorem chain_eq (s : ℕ) (f : ℕ → ℤ) (x : ℤ) (e : x = 2^s) (n i : ℕ) :
    let p := chain s f n (i+1)
    (∑ j ∈ range n, f (i+j+1) * tV x (i+j+1)) =
        p.1.1 * tV x (i+1) - p.1.2 * tV x i ∧
    (∑ j ∈ range n, f (i+j+1) * dt x (i+j+1)) =
        p.2.1 * tV x (i+1) - p.2.2 * tV x i + p.1.1 * dt x (i+1) - p.1.2 * dt x i := by
  induction n generalizing i with
  | zero => simp [chain]
  | succ n ih =>
    let p := chain s f n (i+2)
    have h₁ : (∑ j ∈ range n, f (i+1+j+1) * tV x (i+1+j+1)) =
        p.1.1 * tV x (i+2) - p.1.2 * tV x (i+1) := (ih (i+1)).1
    have h₂ : (∑ j ∈ range n, f (i+1+j+1) * dt x (i+1+j+1)) =
        p.2.1 * tV x (i+2) - p.2.2 * tV x (i+1) + p.1.1 * dt x (i+2) - p.1.2 * dt x (i+1) :=
      (ih (i+1)).2
    have ht : chain s f (n+1) (i+1) =
        ((f (i+1) + (p.1.1 <<< (s+1)) - p.1.2,p.1.1),
         ((p.1.1 <<< 1)+(p.2.1 <<< (s+1))-p.2.2,p.2.1)) := rfl
    have ee (j : ℕ) : i+(j+1)+1 = i+1+j+1 := by omega
    dsimp only
    rw [sum_range_succ',sum_range_succ',ht]
    simp only [ee,h₁,h₂,Nat.add_zero,Int.shiftLeft_eq,pow_succ,pow_zero,←e]
    rw [tV,dt]
    constructor <;> ring

theorem eval_eq (s : ℕ) (d : Bool) (f : ℕ → ℤ) (x : ℤ) (e : x = 2^s) (n : ℕ) :
    evalRow s d f n = ∑ i ∈ range n, f i * basis x d i :=
  match n with
  | 0 => by simp [evalRow]
  | n+1 => by
    have h := chain_eq s f x e n 0
    simp only [Nat.zero_add] at h
    rw [sum_range_succ']
    cases d <;>
      simp only [basis,evalRow,Bool.false_eq_true,if_false,if_true,Int.shiftLeft_eq,←e,
        h.1,h.2,tV,dt] <;> ring

theorem row_eq (t : Tensor) (j k i : ℕ) (hi : i < t.degree+1-k-j) :
    getRow t j k i = t.coeff i j k := by
  have h : rowData t j k = (t.data / 2^(t.bits*id3 t.degree 0 j k)) % 2^(t.bits*(t.degree+1-k-j)) := by
    rw [rowData,slot_eq]
    change (t.data >>> _)/_ % _ = _
    rw [Nat.shiftRight_eq_div_pow,Nat.mul_zero,pow_zero,Nat.div_one]
  rw [getRow,h,slot_mod _ _ _ _ hi,slot_div]
  simp only [Tensor.coeff,id3,Nat.add_zero]

theorem cost_eq (t : Tensor) : cost t = t.cost := by
  simp only [cost,Tensor.cost,sumN_eq]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [row_eq t j k i (mem_range.mp hi)]

theorem calc_eq (t : Tensor) (a : ℕ) : kronVal t a = t.val a xk yk zk := by
  have ex : xk = 2^w := by rw [xk,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
  have ey : yk = 2^(55*w) := by rw [yk,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
  have ez : zk = 2^(3025*w) := by rw [zk,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
  simp only [kronVal,Tensor.val,Int.cast_id]
  rw [eval_eq _ _ _ _ ez]
  refine sum_congr rfl fun k hk => congrArg (· * _) ?_
  rw [eval_eq _ _ _ _ ey]
  refine sum_congr rfl fun j hj => congrArg (· * _) ?_
  rw [eval_eq _ _ _ _ ex]
  exact sum_congr rfl fun i hi => congrArg (· * _) (row_eq t j k i (mem_range.mp hi))

end
end T22.Weak.Model
