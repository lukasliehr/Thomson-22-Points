import T22.RefSixBound
import CAP.Core.PackedLinSound

/-!
A two-mask computation for the signed constant term minus the sum of
the other absolute coefficients. For one biased field q, the high bit
detects q ≥ B. Keeping only the low bits of such fields gives p with
B+2p = q+|q−B|. These linear identities remain valid for packed words.
-/

noncomputable section
namespace T22.Six.Digits
open Finset MvPolynomial CAP

def high (w n x : ℕ) := (x &&& (bias w * ones w n)) >>> (w-1)
def positive (w n x : ℕ) := x &&& ((bias w-1) * high w n x)
def absolute (w n x : ℕ) := bias w * ones w n + 2 * positive w n x - x
def rapid (w n : ℕ) (a : ℤ) : ℤ :=
  if n = 0 then 0 else
  let x := packed w n a
  2 * max 0 (digit w x 0) - digSum w (absolute w n x)

theorem bias_pos (w : ℕ) : 0 < bias w := Nat.two_pow_pos _
theorem bias_lt {w : ℕ} (hw : 1 ≤ w) : bias w < 2^w := by
  rw [two_pow_pred hw]
  have h := bias_pos w
  unfold bias at *
  omega

def flag (w q : ℕ) : ℕ := q / bias w

theorem flag_bound {w q : ℕ} (hw : 1 ≤ w) (hq : q < 2^w) : flag w q < 2 :=
  (Nat.div_lt_iff_lt_mul (bias_pos w)).mpr (hq.trans_eq (two_pow_pred hw))

theorem high_eq {w n x : ℕ} (hw : 1 ≤ w) (hx : x < 2^(w*n)) :
    high w n x = packSum w n (fun i => flag w (slot w x i)) := by
  have e : 2 ^ w - 2 ^ (w-1) = bias w := by
    rw [two_pow_pred hw]; unfold bias; omega
  have h : x &&& (bias w * ones w n) =
      bias w * packSum w n (fun i => flag w (slot w x i)) := by
    have v := packSum_and w n (slot w x) (fun _ => bias w)
      (fun i _ => slot_lt w x i) (fun _ _ => bias_lt hw)
    rw [packSum_slot _ _ _ hx, packSum_const, ← ones_eq _ _ hw] at v
    rw [v, ← packSum_mul]
    exact packSum_congr _ _ fun i _ => by
      simpa only [e, bias, flag] using and_hi w (w-1) (slot w x i) (by omega) (slot_lt _ _ _)
  rw [high, h, Nat.shiftRight_eq_div_pow]
  exact Nat.mul_div_cancel_left _ (bias_pos w)

def keep (w q : ℕ) := q &&& ((bias w-1) * flag w q)

theorem positive_eq {w n x : ℕ} (hw : 1 ≤ w) (hx : x < 2^(w*n)) :
    positive w n x = packSum w n (fun i => keep w (slot w x i)) := by
  have h : ∀ i, (bias w-1)*flag w (slot w x i) < 2^w := fun i =>
    have b := Nat.mul_le_mul_left (bias w-1) (show flag w (slot w x i) ≤ 1 from
      Nat.le_of_lt_succ (flag_bound hw (slot_lt w x i)))
    have a := bias_lt hw
    by rw [mul_one] at b; omega
  have v := packSum_and w n (slot w x) (fun i => (bias w-1)*flag w (slot w x i))
    (fun i _ => slot_lt w x i) (fun i _ => h i)
  rw [packSum_slot _ _ _ hx, packSum_mul] at v
  rw [positive, high_eq hw hx]
  exact v

theorem keep_eq {w q : ℕ} (hw : 1 ≤ w) (hq : q < 2 ^ w) :
    bias w + 2 * keep w q = q + ((q : ℤ) - bias w).natAbs := by
  by_cases h : q < bias w
  · rw [keep, flag, Nat.div_eq_of_lt h, mul_zero, Nat.and_zero]
    omega
  · have hf : flag w q = 1 :=
      have a := flag_bound hw hq
      have b : 1 ≤ flag w q := (Nat.le_div_iff_mul_le (bias_pos w)).mpr (by omega)
      by omega
    have e : q < 2 * bias w := hq.trans_eq (two_pow_pred hw)
    have u : q % bias w = q - bias w := by
      rw [Nat.mod_eq_sub_mod (by omega : bias w ≤ q),Nat.mod_eq_of_lt (by omega : q-bias w < bias w)]
    rw [keep,hf,mul_one,show q &&& (bias w - 1) = q % bias w from Nat.and_two_pow_sub_one_eq_mod _ _,u]
    omega

theorem absolute_eq {w n x : ℕ} (hw : 1 ≤ w) (hx : x < 2^(w*n)) :
    absolute w n x = packSum w n (fun i => (digit w x i).natAbs) := by
  have h := packSum_congr w n
    (f := fun i => bias w + 2 * keep w (slot w x i))
    (g := fun i => slot w x i + (digit w x i).natAbs)
    (fun i _ => keep_eq hw (slot_lt w x i))
  rw [packSum_add, packSum_const, ← ones_eq _ _ hw, packSum_mul, ← positive_eq hw hx,
    packSum_add,packSum_slot _ _ _ hx] at h
  rw [absolute,h,Nat.add_sub_cancel_left]


theorem packed_lt (w n : ℕ) (a : ℤ) : packed w n a < 2^(w*n) :=
  let m := (2:ℤ)^(w*n)
  have hm : 0 < m := by unfold m; positivity
  have hp : (packed w n a : ℤ) = (a + ↑(bias w * CAP.ones w n)) % m :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')
  by exact_mod_cast (show (packed w n a:ℤ)<2^(w*n) from hp.trans_lt (Int.emod_lt_of_pos _ hm))

theorem mass_eq {w n x B : ℕ} (hw : 1 ≤ w) (hx : x < 2^(w*n))
    (hb : B < bias w) (hsmall : n*B < bias w - 1)
    (hd : ∀ i < n, |digit w x i| ≤ (B:ℤ)) :
    (digSum w (absolute w n x) : ℤ) = ∑ i ∈ range n, |digit w x i| := by
  let f i := (digit w x i).natAbs
  have u : ∀ i < n, f i ≤ B :=
    fun i hi => by exact_mod_cast (show (f i:ℤ) ≤ B by simpa [f] using hd i hi)
  have a := bias_lt hw
  have l := fun i hi => (u i hi).trans_lt (hb.trans a)
  have hsum : ∑ i ∈ range n, f i ≤ n*B :=
    by simpa using sum_le_sum (s := range n) (fun i hi => u i (mem_range.mp hi))
  have ht : ∑ i ∈ range n, slot w (packSum w n f) i = ∑ i ∈ range n, f i :=
    sum_congr rfl fun i hi => slot_packSum w n f l i (mem_range.mp hi)
  have hz : ∑ i ∈ range n, slot w (packSum w n f) i < 2^w - 1 :=
    by rw [ht]; omega
  rw [absolute_eq hw hx,digSum_eq _ _ _ (packSum_lt w n f l) hz,ht]
  simp [f]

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
  have hm := mass_eq hs.width (packed_lt _ _ _) (Nat.blt_eq.mp hw) hsmall u
  by
    by_cases b : n = 0
    · simp [b,rapid,score,total_eq]
    · rw [rapid,if_neg b,score,total_eq]
      simp only [hm,split_lower,sum_sub_distrib,sum_ite_eq',mem_range,if_pos (Nat.pos_of_ne_zero b)]

theorem rapid_bound {P : Params} {a : Entry} {F : Poly} (h : Models P a F) (hs : Sound P)
    {n : ℕ} (ok : check P n a = true) (hsmall : n*a.bound < bias P.W - 1)
    {x : Vector6} (hx : Cube x) :
    (rapid P.W n a.num : ℝ) ≤ a.den * eval x F :=
  by rw [rapid_eq h hs ok hsmall]; exact bound h hs ok hx

end T22.Six.Digits
