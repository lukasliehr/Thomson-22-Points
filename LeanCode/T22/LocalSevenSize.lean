import T22.LocalSevenKernel

/-! Bound both parts of a residual before using any of its digits. -/
noncomputable section
namespace T22.Seven
open CAP Finset Price.Chart.Fit

def Limited (l : List Term) := ∀ e ∈ l, e.i+e.j+e.k ≤ 5
def mass (l : List Term) := (l.map (fun t => t.num.natAbs)).sum

theorem legal_eq {l : List Term} (h : legal l = true) :
    Limited l ∧ mass l ≤ 2^60 := by
  simpa only [legal,Limited,mass,Bool.and_eq_true,List.all_eq_true,Nat.ble_eq] using h

def Small (x : Ray) := ∀ n, n ≤ 5 → ∀ a : Fin 6, power x n a ≤ 10*M^n

theorem mon_bound {x y z : Ray} (hx : Small x) (hy : Small y) (hz : Small z)
    {e : Term} (h : e.i+e.j+e.k ≤ 5) (a b c : Fin 6) :
    (mon x y z e a b c).natAbs ≤ e.num.natAbs*(1000*M^5) := by
  have hi := hx e.i (by omega) a
  have hj := hy e.j (by omega) b
  have hk := hz e.k (by omega) c
  simp only [mon,mult,Int.natAbs_mul,Int.natAbs_natCast]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hi hj) hk)).trans ?_
  have he : M^(5-(e.i+e.j+e.k))*M^e.i*M^e.j*M^e.k = M^5 := by
    rw [←pow_add,←pow_add,←pow_add,show 5-(e.i+e.j+e.k)+e.i+e.j+e.k = 5 by omega]
  rw [←he]
  exact le_of_eq (by ring)

theorem pred_bound {x y z : Ray} (hx : Small x) (hy : Small y) (hz : Small z)
    {l : List Term} (h : Limited l) (a b c : Fin 6) :
    (predicted x y z l a b c).natAbs ≤ mass l*(1000*M^5) := by
  induction l with
  | nil => simp [predicted,mass]
  | cons e l ih =>
    have h₁ := mon_bound hx hy hz (h e (List.mem_cons_self ..)) a b c
    have h₂ := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    simp only [predicted,mass,List.map_cons,List.sum_cons,add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁ h₂)

theorem value_bound (w : Bool) (i j k : ℕ) (a b c : Fin 6) (r : Fin 12) :
    |tensor w i j k a b c r| ≤ (2:ℤ)^64 := by
  have h := slot_lt 64 (column w i j k r) (36*a.val+6*b.val+c.val)
  rw [tensor,abs_le]
  omega

theorem amount_bound (d w : Bool) (i j k : ℕ) (a b c : Fin 6) :
    |amount d w i j k a b c| ≤ (2:ℤ)^68 := by
  have h₁ := value_bound w i j k a b c 0
  have h₂ := value_bound w i j k a b c 1
  have h₃ := value_bound w i j k a b c 2
  simp only [abs_le,amount] at h₁ h₂ h₃ ⊢
  split <;> omega

end T22.Seven
