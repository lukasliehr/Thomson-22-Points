import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace T22.FaceDraw
variable {n : ℕ}

def prv (i : Fin n) : Fin n := ⟨if i.val = 0 then n - 1 else i.val-1,by split <;> omega⟩
def nxt (i : Fin n) : Fin n := ⟨if i.val+1 = n then 0 else i.val+1,by split <;> omega⟩

def predPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun := prv
  invFun := nxt
  left_inv i := by
    apply Fin.ext
    simp only [prv,nxt]
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    simp only [prv,nxt]
    by_cases h : i.val+1 = n <;> simp [h]; omega

theorem meet_lower (x y : Fin n) (h : y ≤ x) : ∃ k : ℕ, prv^[k] x = y := by
  induction e : x.val generalizing x with
  | zero => exact ⟨0, by simp; omega⟩
  | succ i ih =>
    by_cases he : x=y
    · exact ⟨0,he⟩
    · exact
        let ⟨n,hn⟩ := ih (prv x) (by simp only [prv,Fin.le_def]; split <;> omega)
          (by simp only [prv]; split <;> omega)
        ⟨n+1,by rw [Function.iterate_succ_apply]; exact hn⟩

theorem meet_all (x y : Fin n) : ∃ k : ℕ, prv^[k] x = y := by
  let z : Fin n := ⟨0,Nat.zero_lt_of_lt x.isLt⟩
  exact
    let ⟨k,hk⟩ := meet_lower x z (Nat.zero_le _)
    let ⟨m,hm⟩ := meet_lower (prv z) y (by simp only [prv,z,Fin.le_def,if_true]; omega)
    ⟨m+1+k, by rw [Function.iterate_add_apply,hk,Function.iterate_succ_apply,hm]⟩

theorem turn_delta (x z : Fin n) :
    (if prv x < z then (1:ℤ) else 0) - (if x < z then (1:ℤ) else 0) =
      (if x=z then (1:ℤ) else 0) - (if x.val=0 then (1:ℤ) else 0) := by
  simp only [prv,Fin.lt_def,Fin.ext_iff]
  split_ifs <;> omega

theorem between (a x : Fin n) (ha : a ≠ x) (hne : prv x ≠ a) :
    (a < prv x ∧ prv x < x) ∨ (prv x < x ∧ x < a) ∨ (x < a ∧ a < prv x) := by
  have h₀ : (prv x).val ≠ a.val := fun h => hne (Fin.ext h)
  simp only [prv,Fin.lt_def] at h₀ ⊢
  split_ifs at h₀ ⊢ <;> omega
end T22.FaceDraw
