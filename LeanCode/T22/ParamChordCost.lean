import T22.ParamOuterPacked
import T22.ParamChordLine
import T22.RankCalCover

/-! The length multipliers and the seven signed angular multipliers
use the same Bernstein weights on the selected chord interval. -/
noncomputable section
namespace T22.Price.Chart.Nonedge
open Finset Rank
open Cal (J Segment basis row)
open Lanes (Order)
set_option maxHeartbeats 1500000

theorem cost_le {r s : ℝ} {p : J → Order → ℤ} {q : J → ℤ}
    (T : Price.Table (fun i : Order => i.val+1) r p q)
    (g : Order → ℤ) {m : ℤ} {u v : J → ℤ} {A B : ℕ}
    (hu : 2^26*(r*s) ≤ ∑ j, T.w j*((u j:ℝ)*T.d j))
    (hv : 2^26*(r*r) ≤ ∑ j, T.w j*((v j:ℝ)*T.d j))
    (hr : 0 < r) (h : ∀ j, m ≤ points g (p j) (q j) A B (u j) (v j)) :
    (m:ℝ)/2^56 + (A*s+B*r)/2^30 ≤
      r⁻¹ - 2*(∑ i, (g i:ℝ)*leg (i.val+1) (1-r^2/2))/2^30 := by
  let z := fun j => (m:ℝ) + (A:ℝ)*(u j:ℝ) + (B:ℝ)*(v j:ℝ)
  have hz (j : J) : z j ≤ (Price.score g (p j) (q j):ℝ) := by
    have e : m + A*u j + B*v j ≤ Price.score g (p j) (q j) := by
      have hh := h j
      unfold points at hh
      rw [add_assoc]
      exact le_sub_iff_add_le.mp hh
    unfold z
    exact_mod_cast e
  have he : r*(m:ℝ) + A*(2^26*(r*s)) + B*(2^26*(r*r)) ≤
      2^56 - r*(2^26*∑ i, 2*((g i:ℝ)*leg (i.val+1) (1-r^2/2))) := by
    calc
      _ ≤ r*(m:ℝ) + A*(∑ j, T.w j*((u j:ℝ)*T.d j)) +
            B*(∑ j, T.w j*((v j:ℝ)*T.d j)) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg A)))
          (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg B))
      _ = ∑ j, T.w j * (z j*T.d j) := by
        rw [congrArg (fun a : ℝ => a*(m:ℝ)) T.den.symm]
        simp only [sum_mul,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun j _ => by unfold z; ring
      _ ≤ _ :=
        (sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (hz j) (T.d_pos j).le).trans (Price.row_le T g j))
          (T.w_nonneg j)).trans_eq (Price.weighted_sum T g)
  rw [← mul_sum] at he
  exact le_of_mul_le_mul_left (by linarith only [he,mul_inv_cancel₀ hr.ne']) hr

theorem valid_products {z : TypeKey} {t : ℝ} (ht : t ∈ Set.Icc z.lower z.upper) :
    -1 ≤ t ∧ t < 1 := by
  have h (c : ℕ) (x : ℝ) : -1 ≤ pathMin c x := by
    unfold pathMin
    have hu : 0 ≤ 2*x^2 / (c * ((205+795*(c:ℝ))/1000)) := by positivity
    linarith only [hu]
  constructor
  · apply le_trans _ ht.1
    unfold TypeKey.lower
    split
    · split_ifs <;> norm_num
    · exact (h _ _).trans (le_max_left _ _)
  · refine ht.2.trans_lt ?_
    unfold TypeKey.upper
    split_ifs <;> norm_num

theorem local_bound {z : TypeKey} {g : Order → ℤ} {m : ℤ} {A B : ℕ} {t : ℝ}
    (hz : z.admissible) (hc : check g m z.index A B = true)
    (ht : t ∈ Set.Icc z.lower z.upper) :
    (m:ℝ)/2^56 + (A*Chart.plus t + B*Chart.minus t)/2^30 ≤
      (Chart.minus t)⁻¹ - 2*(∑ i, (g i:ℝ)*leg (i.val+1) t)/2^30 := by
  have hd := range_of_check hc
  have ha := Cal.accurate hd.2
  have hp := valid_products ht
  let r := Chart.minus t
  have hw : 0 < 2-2*t := by linarith only [hp.2]
  have hr : 0 < r := Real.sqrt_pos.mpr hw
  have e : r^2 = 2-2*t := Real.sq_sqrt hw.le
  have he : (Chart.plus t)^2 = 4-r^2 :=
    (Real.sq_sqrt (by linarith only [hp.1] : 0 ≤ 2+2*t)).trans (by linarith only [e])
  have hb := Cal.contained ha hz ht hr e
  obtain ⟨i,hi,hl,hu⟩ := Lanes.locate _ _ hb.1 31 hb.2
  obtain ⟨x,y,hx,hy,hs,hv⟩ := Lanes.barycentric hl hu
  let s : Segment := ⟨i,Nat.lt_succ_of_le hi⟩
  let T := base (basis z.index) ha.good s hx hy hs hv
  have hlens := lengths (certified hd.1 hd.2) ha.good s hx hy hs hv hr he
  have bound := cost_le T g (A := A) (B := B) (m := m)
    (u := fun j => length (info z.index).upper (row s j))
    (v := fun j => length (info z.index).lower (row s j)) hlens.1 hlens.2 hr
    (fun j => score_of_check hc (row s j))
  simpa only [show 1-r^2/2=t by linarith only [e]] using bound

end T22.Price.Chart.Nonedge
#print axioms T22.Price.Chart.Nonedge.local_bound
