import T22.RefSixRapid
import T22.RefStrongBound

/-! Use the two-mask absolute-value identity with the degree and
coefficient bounds for a ternary polynomial. -/
noncomputable section
namespace T22.Labelled.Digits
open T22.Labelled.Kronecker Finset CAP
open CAP.Wsos (Params ev)
open T22.Six.Digits (absolute)

def rapid (w n : ℕ) (a : ℤ) : ℤ :=
  if n = 0 then 0 else
  let x := packed w n a
  2 * max 0 (digit w x 0) - digSum w (absolute w n x)

theorem split_lower (i : ℕ) (u : ℤ) :
    lowerDigit i u = (if i = 0 then 2*max 0 u else 0) - |u| := by
  by_cases h : i = 0
  · simp only [h,lowerDigit,if_true]
    rcases le_total 0 u with e|e
    · rw [abs_of_nonneg e,max_eq_right e]; omega
    · rw [abs_of_nonpos e,max_eq_left e]; omega
  · simp [lowerDigit,h]

theorem rapid_eq {P : Params} {a : Entry} {F : Poly} (h : Models P a F) (hs : Sound P)
    {n : ℕ} (ok : check P n a = true) (hsmall : n*a.bound < bias P.W - 1) :
    rapid P.W n a.num = score P.W n a.num :=
  let ⟨_hd,G,hb,he,_hl⟩ := h
  let ⟨h₁,hp⟩ := Bool.and_eq_true_iff.mp ok
  let ⟨h₂,hw⟩ := Bool.and_eq_true_iff.mp h₁
  let ⟨hn,hg⟩ := Bool.and_eq_true_iff.mp h₂
  have hg' := hb.mono le_rfl (Nat.ble_eq.mp hg)
  have h₃ : (packed P.W n (ev P G) : ℤ) = ev P G + ↑(bias P.W * ones P.W n) :=
    by rw [he]; exact eq_of_beq hp
  have e := digit_eq hs hg' (Nat.blt_eq.mp hw) (Nat.ble_eq.mp hn) h₃
  have u : ∀ i < n, |digit P.W (packed P.W n a.num) i| ≤ (a.bound:ℤ) :=
    fun i hi =>
      have eq := e i (hi.trans_le (Nat.ble_eq.mp hn))
      by rw [limited,if_pos hi,he] at eq
         rw [eq]; exact slot_bound hs hg' i
  have hm : (digSum P.W (absolute P.W n (packed P.W n a.num)) : ℤ) =
      ∑ i ∈ range n, |digit P.W (packed P.W n a.num) i| :=
    Six.Digits.mass_eq hs.width (Six.Digits.packed_lt _ _ _) (Nat.blt_eq.mp hw) hsmall u
  by
    by_cases b : n = 0
    · simp [b,rapid,score,total_eq]
    · rw [rapid,if_neg b,score,total_eq]
      simp only [hm,split_lower,sum_sub_distrib,sum_ite_eq',mem_range,if_pos (Nat.pos_of_ne_zero b)]

end T22.Labelled.Digits
