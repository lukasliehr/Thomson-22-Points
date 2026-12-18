import T22.LocalAngleOps
import CAP.Wsos.Kron

/-! Coefficient and degree bounds needed for Kronecker substitution.
The derivative basis uses the same degree bound as its value. -/
namespace T22.Strong.Model
open Finset CAP.Wsos MvPolynomial
noncomputable section

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => exact (congrArg (· + f n) ih).trans (sum_range_succ f n).symm

theorem bd_dt (j : Fin 3) : ∀ n, Bd (dt (X j : Poly) n) (4^n) n
  | 0 => by simpa [dt] using Bd.zero.mono (by decide : 0 ≤ 1) le_rfl
  | 1 => by simpa [dt] using Bd.one.mono (by decide : 1 ≤ 4) (by decide : 0 ≤ 1)
  | n+2 =>
    have h₂ : Bd (2:Poly) 2 0 := by simpa using Bd.natCast 2
    have h₁ := (h₂.mul (tV_bd' j (n+1))).mono le_rfl (by omega : 0+(n+1) ≤ n+2)
    have h₃ := ((h₂.mul (Bd.X j)).mul (bd_dt j (n+1))).mono le_rfl
      (by omega : 0+1+(n+1) ≤ n+2)
    have h₄ := (h₁.add h₃).sub ((bd_dt j n).mono le_rfl (by omega : n ≤ n+2))
    have p : 3^n ≤ (4:ℕ)^n := Nat.pow_le_pow_left (by decide) _
    by
      rw [dt]
      exact h₄.mono (by simp only [pow_succ];omega) le_rfl

theorem bd_basis (j : Fin 3) (b : Bool) (i : ℕ) :
    Bd (basis (X j:Poly) b i) (4^i) i :=
  by cases b <;> [exact (tV_bd' j i).mono (Nat.pow_le_pow_left (by decide) _) le_rfl;
    exact bd_dt j i]

private theorem bd_num (c : ℤ) : Bd (c:Poly) c.natAbs 0 :=
  (Bd.C (Int.abs_eq_natAbs c).le).congr
    (by simpa only [Int.cast_id] using map_intCast (C : ℤ →+* Poly) c)

theorem bd_val (t : Tensor) (a : ℕ) :
    Bd (t.val a (X 0:Poly) (X 1) (X 2)) (t.cost * 4^t.degree) t.degree := by
  simp only [Tensor.val,Tensor.cost,sumN_eq,sum_mul]
  refine Bd.sum _ _ _ _ fun k hk => Bd.sum _ _ _ _ fun j hj => Bd.sum _ _ _ _ fun i hi => ?_
  have hd : i+j+k ≤ t.degree := by
    simp only [mem_range] at hi hj hk
    omega
  have hb := (((bd_num (t.coeff i j k)).mul (bd_basis 0 (a==0) i)).mul
    (bd_basis 1 (a==1) j)).mul (bd_basis 2 (a==2) k)
  refine hb.mono ?_ (by omega)
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add,← add_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)

theorem bd_series {t : Tensor} {a : ℕ} (ht : t.cost ≤ 2^57) (hd : t.degree ≤ 31) :
    Bd (t.val a (X 0:Poly) (X 1) (X 2)) (2^119) 31 :=
  (bd_val t a).mono ((Nat.mul_le_mul ht (Nat.pow_le_pow_right (by decide : 0 < 4) hd)).trans
    (by decide)) hd

theorem bd_raw : Bd (rawModel (X 0:Poly) (X 1) (X 2)) (2^127) 31 :=
  have hp : Bd (rawModel (X 0:Poly) (X 1) (X 2))
      ((range 11).card * ((range 11).card * ((range 11).card * (2^56 * 3^30)))) 31 := by
    refine Bd.sum_le _ _ _ _ fun i hi => Bd.sum_le _ _ _ _ fun j hj =>
      Bd.sum_le _ _ _ _ fun k hk => ?_
    simp only [mem_range] at hi hj hk
    have hc : (num i j k).natAbs ≤ 2^56 := by
      have hu := CAP.slot_lt 56 data (121*i+11*j+k)
      unfold num
      omega
    have hb := (((bd_num (num i j k)).mul (tV_bd' 0 i)).mul (tV_bd' 1 j)).mul (tV_bd' 2 k)
    refine hb.mono ?_ (by omega)
    rw [mul_assoc,mul_assoc,← pow_add,← pow_add]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by decide) (by omega))
  hp.mono (by simp) le_rfl

def layout : Params := ⟨184,35,1225,41651,34,0,0,0,0,0,0,0,0,0,0⟩

theorem injective : LayoutInj 34 35 1225 :=
  fun a b c a' b' c' h h' he =>
    have h₀ : a = a' := by omega
    have h₁ : b = b' := by omega
    ⟨h₀,h₁,by omega⟩

theorem lift_eq {p q : Poly} (hp : Bd p (2^178) 34) (hq : Bd q (2^178) 34)
    (he : ev layout p = ev layout q) : p = q :=
  sub_eq_zero.mp (kron_zero layout injective (by decide) (by decide) (by decide) (by decide)
    (hp.sub hq) (by decide) (by rw [map_sub,he,sub_self]))

end
end T22.Strong.Model
