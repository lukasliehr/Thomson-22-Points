import T22.ChartHeightKernel
import CAP.Core.Kronecker
import CAP.Wsos.Gram

/-! Kronecker substitution on a rectangular tensor. Separate coordinate
degrees allow a spacing of 25 rather than the full total-degree spacing. -/
noncomputable section
namespace T22.Price.Chart.Fit.Height
open Finset MvPolynomial
set_option exponentiation.threshold 512
open CAP.Wsos (Poly Bd ev tV)

def Rect (p : Poly) (n : ℕ) : Prop := ∀ i, degreeOf i p ≤ n

theorem eval_cube (p : Poly) (h : Rect p 24) :
    ev params p = ∑ s ∈ range 15625, coeff (CAP.unpos 25 s) p * (2:ℤ)^(320*s) :=
  have hb (m) (hm : m ∈ p.support) (i) : m i < 25 :=
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans (h i))
  have step : ∀ m, CAP.Wsos.pos params m = CAP.pos 25 m :=
    fun m => by simp only [CAP.Wsos.pos,params,CAP.pos]; ring
  by rw [CAP.Wsos.ev_eq]
     rw [← sum_filter_of_ne (p := fun s => CAP.unpos 25 s ∈ p.support)
       (fun s _ hs => mem_support_iff.mpr (fun h0 => hs (by rw [h0,zero_mul])))]
     refine sum_nbij' (CAP.pos 25) (CAP.unpos 25) ?_ ?_ ?_ ?_ ?_
     · intro m hm
       rw [mem_filter,mem_range,CAP.unpos_pos (hb m hm)]
       exact ⟨CAP.pos_lt (hb m hm), hm⟩
     · exact fun _ hs => (mem_filter.mp hs).2
     · exact fun m hm => CAP.unpos_pos (hb m hm)
     · exact fun s _ => CAP.pos_unpos _ _
     · intro m hm
       rw [CAP.unpos_pos (hb m hm),step]
       rfl

theorem rect_zero {p : Poly} {d : ℕ} (hb : Bd p (2^318) d) (hr : Rect p 24)
    (h : ev params p = 0) : p = 0 :=
  have hx (i : ℕ) (_ : i < 15625) : |coeff (CAP.unpos 25 i) p| < (2:ℤ)^320 :=
    (hb.coeff_le _).trans_lt (by decide +kernel)
  have he := (eval_cube p hr).symm.trans h
  have hh := CAP.Wsos.digits_unique 320 15625 _ hx (by rw [he])
  by ext m
     by_cases hm : m ∈ p.support
     · have hu (i) : m i < 25 := Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans (hr i))
       simpa only [CAP.unpos_pos hu,coeff_zero] using hh (CAP.pos 25 m) (CAP.pos_lt hu)
     · rw [notMem_support_iff.mp hm,coeff_zero]

theorem eq_of_test {p q : Poly} {d e : ℕ} (hp : Bd p (2^317) d) (hq : Bd q (2^317) e)
    (rp : Rect p 24) (rq : Rect q 24) (test : ev params p = ev params q) : p = q :=
  sub_eq_zero.mp (rect_zero
    (((hp.mono le_rfl (le_max_left d e)).sub
      (hq.mono le_rfl (le_max_right d e))).mono (by decide) le_rfl)
    (fun i => (degreeOf_sub_le _ _ _).trans (max_le (rp i) (rq i)))
    (by rw [map_sub,test,sub_self]))

theorem one_degree (i j : Fin 3) (n : ℕ) :
    degreeOf i (tV (X j : Poly) n) ≤ if i = j then n else 0 :=
  if e : i = j then by
    rw [if_pos e]
    exact (degreeOf_le_totalDegree _ _).trans (CAP.Wsos.tV_bd' j n).totalDegree_le
  else by
    rw [if_neg e]
    induction n using Nat.twoStepInduction with
    | zero => simp [tV]
    | one => simp [tV,degreeOf_X_of_ne e]
    | more n ih ih' =>
      have h₂ : degreeOf i (2 : Poly) ≤ 0 :=
        (degreeOf_le_totalDegree _ _).trans (by simpa using (Bd.natCast 2).totalDegree_le)
      have x : degreeOf i (2 * (X j : Poly)) ≤ 0 :=
        (degreeOf_mul_le _ _ _).trans (by simpa [degreeOf_X_of_ne e] using h₂)
      rw [tV]
      exact (degreeOf_sub_le _ _ _).trans (max_le
        ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add x ih')) ih)

theorem tensor_rect (A : Tensor) (n : ℕ) (hs : A.size ≤ n+1) :
    Rect (A.val (X 0) (X 1) (X 2)) n :=
  have h (p : Fin 3) (i j k : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n) :
      degreeOf p ((A.coeff i j k:Poly) * tV (X 0) i * tV (X 1) j * tV (X 2) k) ≤ n :=
    have hb : degreeOf p (A.coeff i j k:Poly) ≤ 0 :=
      (degreeOf_le_totalDegree _ _).trans ((Bd.C (Int.abs_eq_natAbs (A.coeff i j k)).le).totalDegree_le.trans_eq rfl
        |> fun t => by simpa using t)
    have h₁ := (degreeOf_mul_le p (A.coeff i j k:Poly) _).trans (Nat.add_le_add hb (one_degree p 0 i))
    have h₂ := (degreeOf_mul_le p _ _).trans (Nat.add_le_add h₁ (one_degree p 1 j))
    have h₃ := (degreeOf_mul_le p _ _).trans (Nat.add_le_add h₂ (one_degree p 2 k))
    h₃.trans (by fin_cases p <;> simp <;> omega)
  fun p => by
    simp only [Tensor.val,sum_mul]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk =>
      (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j hj =>
        (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i hi => ?_)))
    exact h p i j k (Nat.le_of_lt_succ ((mem_range.mp hi).trans_le hs))
      (Nat.le_of_lt_succ ((mem_range.mp hj).trans_le hs))
      (Nat.le_of_lt_succ ((mem_range.mp hk).trans_le hs))

end T22.Price.Chart.Fit.Height
