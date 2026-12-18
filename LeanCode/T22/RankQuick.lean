import T22.RankLink

/-! A polynomial nonnegative on [a,b) is nonnegative at b by continuity.
Reuse the forward test on single intervals. The longer split lists retain
Lean4CAP's full cover, including its final reverse comparison. -/
noncomputable section
namespace T22.Rank.Direct.Curve
open CAP CAP.Enum CAP.UniPos Scalar Bank Finset

theorem closedPiece (p l r : ℕ) (hlr : l < r) (h : pieceOk params p l r = true)
    {w : ℝ} (hl : (l:ℝ) ≤ w) (hr : w ≤ r) : 0 ≤ pEvalG params p w :=
  have hlr' : (l:ℝ) ≠ r := (Nat.cast_lt.mpr hlr : (l:ℝ) < r).ne
  have co : Continuous (pEvalG params p) := by
    unfold pEvalG
    exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)
  have good (z : ℝ) (hz : z ∈ Set.Ico (l:ℝ) (r:ℝ)) : 0 ≤ pEvalG params p z :=
    let a := (z-l)/(r-z)
    have hq : 0 < (r:ℝ) - z := sub_pos.mpr hz.2
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hz.1) hq.le
    have he : (l:ℝ) + r*a - params.off*(1+a) = z*(2^params.s*(1+a)) := by
      simp only [a, params, Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul]
      field_simp
      ring
    nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
      (piece_sign _ _ _ _ (by decide) h z a ha he)) (by positivity)
  le_on_closure (f := fun _ => (0:ℝ)) (g := pEvalG params p)
    good continuousOn_const co.continuousOn (by rw [closure_Ico hlr']; exact ⟨hl,hr⟩)

def quickCheck (p : Power) (u v : ℕ) : List ℕ → Bool
  | [] =>
    let c := coeff p u v
    let z := pack c
    Nat.blt (x u) (x v) &&
      (allBelow (fun k => coefZG params z k == c k) 10 &&
       pieceOk params z (x u) (x v))
  | l => check p u v l

theorem quick_sound {p : Power} {u v : ℕ} {l : List ℕ} (hc : quickCheck p u v l = true)
    {w : ℝ} (ha : (x u:ℝ) ≤ w) (hb : w ≤ x v) : 0 ≤ eval9 (coeff p u v) w :=
  match l with
  | [] =>
    let ⟨ht,e⟩ := Bool.and_eq_true_iff.mp hc
    let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp e
    have hs : pEvalG params (pack (coeff p u v)) w = eval9 (coeff p u v) w :=
      sum_congr rfl fun i hi => by rw [eq_of_beq ((allBelow_iff _ _).mp he i (mem_range.mp hi))]
    (closedPiece _ _ _ (Nat.blt_eq.mp ht) hp ha hb).trans_eq hs
  | _::_ => check_sound hc ha hb

theorem quick_lt {p : Power} {u v : ℕ} {l : List ℕ} (hc : quickCheck p u v l = true) :
    x u < x v := by
  cases l <;> exact Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hc).1

variable {u v : ℕ} {p : Power} {l : List ℕ}

theorem quick_segment {k : Kind} {a m z : ℕ} {t : ℝ} (ht : p.test k a = true)
    (hc : quickCheck p u v l = true) (ha : (x u:ℝ) ≤ 1024*t+1024)
    (hb : 1024*t+1024 ≤ x v) (h1 : above m z u) (h2 : above m z v) : support k a m z t :=
  have hn : (x u:ℝ) < x v := Nat.cast_lt.mpr (quick_lt hc)
  have hd : 0 < (p.d:ℝ) := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp ht).1)
  have he := quick_sound hc ha hb
  have hx : (m:ℝ)-offset ≤ y u + 32*((z:ℝ)-Bin.biasZ)*((x u:ℝ)-1024) := by
    exact_mod_cast (show (m:ℤ)-offset ≤ _ from h1)
  have hy : (m:ℝ)-offset ≤ y v + 32*((z:ℝ)-Bin.biasZ)*((x v:ℝ)-1024) := by
    exact_mod_cast (show (m:ℤ)-offset ≤ _ from h2)
  have hg : (y u:ℝ)*(x v-(1024*t+1024)) + y v*(1024*t+1024-x u) ≤
      ((x v:ℝ)-x u) * (2^38 * ((a:ℝ)*amount k t - t^2)) := by
    rw [eval_coeff, Power.sound ht] at he
    exact le_of_mul_le_mul_left (by linarith only [he]) hd
  by
    unfold support
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith only [hg, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha)]

def qTests (b n : ℕ) (p : Power) (s : Splits) :=
  allBelow (fun i => quickCheck p (get b i) (get b (i+1)) (extra i s)) n

def qValid (b n : ℕ) (p : Power) (s : Splits) (k : Kind) (a : ℕ) :=
  Nat.ble 1 n && (Nat.ble 1 k.interval.den &&
  (start b k && (finish b n k &&
  (p.test k a && (ordered b n && qTests b n p s)))))

variable {k : Kind} {b n a : ℕ} {p : Power} {s : Splits}

theorem quick (h : qValid b n p s k a = true) : guarantee k a b :=
  have hv : 0 < n ∧ 0 < k.interval.den ∧ start b k = true ∧ finish b n k = true ∧
      p.test k a = true ∧ ordered b n = true ∧ qTests b n p s = true := by
    simp only [qValid,Bool.and_eq_true,Nat.ble_eq] at h
    exact h
  let ⟨hn,hd,hl,hu,hp,ho,hs⟩ := hv
  fun t ht z hz pos _ =>
    let ⟨ha,hb⟩ := bounds hd hl hu ht
    let ⟨i,hi,h1,h2⟩ := bracket b _ ha n hn hb
    quick_segment hp ((allBelow_iff _ _).mp hs i hi) h1 h2
      (ordered.bound ho hz pos hi.le) (ordered.bound ho hz pos hi)

end T22.Rank.Direct.Curve
