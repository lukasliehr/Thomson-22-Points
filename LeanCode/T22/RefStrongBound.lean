import T22.RefStrongDigits

/-! Lower bounds for rational polynomials on a cube. In C14 there is
enough margin to use the monomial basis directly, saving the separate
transport of a full table of Chebyshev remainders. -/
noncomputable section
namespace T22.Labelled.Digits
open T22.Labelled.Kronecker Finset MvPolynomial
open CAP.Wsos (Params Bd ev pos)

def lowerDigit (i : ℕ) (u : ℤ) : ℤ := if i = 0 then u else -|u|

def total (f : ℕ → ℤ) : ℕ → ℤ :=
  Nat.rec (motive := fun _ => ℤ) 0 (fun i a => a + f i)

theorem total_eq (f : ℕ → ℤ) : ∀ n : ℕ, total f n = ∑ i ∈ range n, f i
  | 0 => (sum_range_zero _).symm
  | n+1 => (congrArg (· + f n) (total_eq f n)).trans (sum_range_succ _ n).symm

theorem monomial_lower {P : Params} (hs : Sound P) {x : Vector3} (hx : Cube x)
    (m : Mon) (a : ℤ) :
    (lowerDigit (pos P m) a : ℝ) ≤ (a:ℝ) * ∏ i, x i ^ m i :=
  if h : pos P m = 0 then
    have h₁ := Nat.le_mul_of_pos_left (m 1) hs.first
    have h₂ := Nat.le_mul_of_pos_left (m 2) (hs.first.trans hs.second)
    have hm : m = 0 := Finsupp.ext fun i => by
      unfold pos at h
      have h₀ : m 0 = 0 := by omega
      have h₃ : m 1 = 0 := by omega
      have h₄ : m 2 = 0 := by omega
      fin_cases i <;> first | exact h₀ | exact h₃ | exact h₄
    by simp [lowerDigit,hm,pos]
  else
    have hp : |∏ i, x i ^ m i| ≤ 1 :=
      by rw [abs_prod]
         exact prod_le_one (fun _ _ => abs_nonneg _)
           (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
    have he : |(a:ℝ) * ∏ i, x i ^ m i| ≤ |(a:ℝ)| :=
      (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (mul_one _))
    by simpa only [lowerDigit,if_neg h,Int.cast_neg,Int.cast_abs] using (abs_le.mp he).1

theorem sum_lower {P : Params} (hs : Sound P) {G : CAP.Wsos.Poly} (hg : G.totalDegree ≤ P.D)
    {x : Vector3} (hx : Cube x) :
    ((∑ i ∈ range P.slots, lowerDigit i (atSlot P G i) : ℤ) : ℝ) ≤ eval x (liftZ G) :=
  let f := fun m : Mon => (↑(coeff m G):ℝ) * ∏ i, x i ^ m i
  have h (i : ℕ) :
      (lowerDigit i (atSlot P G i) : ℝ) ≤ ∑ m ∈ G.support with pos P m = i, f m :=
    if e : (G.support.filter fun m => pos P m = i).Nonempty then
      let ⟨m,hm⟩ := e
      have u := mem_filter.mp hm
      have h₁ := slot_sum hs hg i m u.1 u.2 (fun m => coeff m G)
      have h₂ := slot_sum hs hg i m u.1 u.2 f
      by rw [atSlot,h₁,h₂,← u.2]
         exact monomial_lower hs hx _ _
    else by simp only [atSlot,not_nonempty_iff_eq_empty.mp e,sum_empty,lowerDigit,abs_zero,neg_zero,
      ite_self,Int.cast_zero,le_refl]
  have e := sum_le_sum (s := range P.slots) (fun i _ => h i)
  (Int.cast_sum _ _).trans_le (e.trans_eq
    ((sum_fiberwise_of_maps_to (in_range hs hg) f).trans
      (by rw [liftZ,eval_map,eval₂_eq']; rfl)))

def score (w n : ℕ) (a : ℤ) :=
  let x := packed w n a
  total (fun i => lowerDigit i (digit w x i)) n

def check (P : Params) (n : ℕ) (a : Entry) : Bool :=
  Nat.ble n P.slots && Nat.ble a.deg P.D && Nat.blt a.bound (bias P.W) &&
    ((packed P.W n a.num : ℤ) == a.num + ↑(bias P.W * CAP.ones P.W n))

theorem bound {P : Params} {a : Entry} {F : Poly} (h : Models P a F) (hs : Sound P)
    {n : ℕ} (ok : check P n a = true) {x : Vector3} (hx : Cube x) :
    (score P.W n a.num : ℝ) ≤ a.den * eval x F :=
  let ⟨_hd,G,hb,he,hl⟩ := h
  let ⟨h₁,hp⟩ := Bool.and_eq_true_iff.mp ok
  let ⟨h₂,hw⟩ := Bool.and_eq_true_iff.mp h₁
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp h₂
  have hg' := hb.mono le_rfl (Nat.ble_eq.mp hg)
  have h₃ : (packed P.W n (ev P G) : ℤ) = ev P G + ↑(bias P.W * CAP.ones P.W n) :=
    by rw [he]; exact eq_of_beq hp
  have e := digit_eq hs hg' (Nat.blt_eq.mp hw) (Nat.ble_eq.mp hn) h₃
  have hc : score P.W n a.num = ∑ i ∈ range P.slots, lowerDigit i (atSlot P G i) :=
    calc
      _ = ∑ i ∈ range n, lowerDigit i (atSlot P G i) :=
        by rw [←he,score,total_eq]
           exact sum_congr rfl fun i hi => congrArg _ ((if_pos (mem_range.mp hi)).symm.trans
             (e i ((mem_range.mp hi).trans_le (Nat.ble_eq.mp hn))))
      _ = _ := sum_subset (range_mono (Nat.ble_eq.mp hn)) fun i hi hi' =>
        by rw [← e i (mem_range.mp hi),limited,if_neg (mem_range.not.mp hi')]
           simp [lowerDigit]
  by simpa only [← hc,hl,map_mul,eval_C] using sum_lower hs hg'.totalDegree_le hx

end T22.Labelled.Digits
