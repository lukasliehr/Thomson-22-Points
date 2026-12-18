import T22.RankQuick

/-! Exact reuse of a contiguous interval of previously verified affine
segments. A comparison includes the complete pair of 144-bit endpoints,
including the low and high slope guards. -/
noncomputable section
namespace T22.Rank.Direct.Curve
open CAP CAP.Enum Bank Scalar

def window (b i n : ℕ) :=
  Nat.land (Nat.shiftRight b (Nat.mul 144 i)) (mask (Nat.mul 144 n))

theorem read_window (b i j n : ℕ) (h : j < n) :
    get (window b i n) j = get b (i+j) := by
  change slot 144 ((b >>> (144*i)) &&& mask (144*n)) j = _
  rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, slot_mod _ _ n j h, slot_div]

def cell (b i : ℕ) (p : Power) : Prop :=
  checkKnot (get b i) = true ∧ jump (get b i) (get b (i+1)) = true ∧
    ∃ l, quickCheck p (get b i) (get b (i+1)) l = true

def complete (b n : ℕ) (p : Power) : Prop := ∀ i < n, cell b i p

def run (b start count : ℕ) (p : Power) (s : Splits) :=
  allBelow (fun i =>
    let j := Nat.add start i
    let u := get b j
    let v := get b (j+1)
    checkKnot u && (jump u v && quickCheck p u v (extra j s))) count

variable {b n a r t : ℕ} {s : Splits} {p : Power}

theorem run_sound (h : run b a n p s = true) {i : ℕ} (hl : a ≤ i) (hu : i < a+n) :
    cell b i p :=
  have hp : checkKnot (get b i) = true ∧ jump (get b i) (get b (i+1)) = true ∧
      quickCheck p (get b i) (get b (i+1)) (extra i s) = true := by
    simpa only [Bool.and_eq_true, Nat.add_eq, Nat.add_sub_of_le hl] using!
      (allBelow_iff _ _).mp h (i-a) (by omega)
  ⟨hp.1,hp.2.1,_,hp.2.2⟩

theorem standalone (h : run b 0 n p s = true) : complete b n p :=
  fun _ hi => run_sound h (Nat.zero_le _) (by omega)

structure Patch where
  left : ℕ
  reused : ℕ
  old : ℕ
  cuts : Splits

def transfer (r t b n : ℕ) (p : Power) (w : Patch) :=
  Nat.ble (w.old+w.reused) t &&
  (Nat.ble (w.left+w.reused) n &&
  (Nat.beq (window r w.old (w.reused+1)) (window b w.left (w.reused+1)) &&
  (run b 0 w.left p w.cuts && run b (w.left+w.reused) (n-(w.left+w.reused)) p w.cuts)))

theorem transfer_sound {w : Patch} (old : complete r t p) (h : transfer r t b n p w = true) :
    complete b n p :=
  have hv : w.old+w.reused ≤ t ∧ w.left+w.reused ≤ n ∧
      window r w.old (w.reused+1) = window b w.left (w.reused+1) ∧
      run b 0 w.left p w.cuts = true ∧
      run b (w.left+w.reused) (n-(w.left+w.reused)) p w.cuts = true := by
    simpa only [transfer, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] using h
  have eq (j : ℕ) (hj : j ≤ w.reused) : get r (w.old+j) = get b (w.left+j) := by
    rw [← read_window r w.old j (w.reused+1) (by omega), hv.2.2.1,
        read_window _ _ _ _ (by omega)]
  fun i hi =>
    if hl : i < w.left then run_sound hv.2.2.2.1 (Nat.zero_le _) (by omega)
    else if hu : w.left+w.reused ≤ i then run_sound hv.2.2.2.2 hu (by omega)
    else
      have ho := old (w.old + (i-w.left)) (by omega)
      have e1 : get r (w.old + (i-w.left)) = get b i := by
        rw [eq _ (by omega), Nat.add_sub_of_le (by omega)]
      have e2 : get r (w.old + (i-w.left)+1) = get b (i+1) := by
        rw [Nat.add_assoc, eq _ (by omega), ← Nat.add_assoc, Nat.add_sub_of_le (by omega)]
      by simpa only [cell, e1, e2] using ho

def ends (b n : ℕ) (a : Grid) :=
  Nat.ble 1 n && (Nat.ble 1 a.den &&
   (Nat.blt b (Nat.shiftLeft 1 (144*(n+1))) &&
    (checkKnot (get b n) &&
     (decide (((x (get b 0):ℤ)-1024)*a.den ≤ 1024*a.start) &&
      decide (1024*(a.start+a.step) ≤ ((x (get b n):ℤ)-1024)*a.den)))))

def inside (a : Grid) (t : ℝ) : Prop :=
  (a.start:ℝ) ≤ t * a.den ∧ t * a.den ≤ (a.start:ℝ)+a.step

def covers (k : Kind) (a b : ℕ) (d : Grid) : Prop :=
  ∀ t : ℝ, inside d t → ∀ z : ℕ, z < 2^32 →
    ∀ pos : ℕ, pos < 1024 → support k a (bid z (get b pos)) z t

theorem from_curve {k : Kind} {d : Grid} (hc : complete b n p)
    (hp : p.test k a = true) (he : ends b n d = true) : covers k a b d :=
  have hv : 0 < n ∧ 0 < d.den ∧ Nat.blt b (Nat.shiftLeft 1 (144*(n+1))) = true ∧
      checkKnot (get b n) = true ∧
      ((x (get b 0):ℤ)-1024)*d.den ≤ 1024*d.start ∧
      1024*(d.start+d.step) ≤ ((x (get b n):ℤ)-1024)*d.den := by
    simp only [ends, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at he
    exact he
  let ⟨hn,hd,hsize,hk,hl,hu⟩ := hv
  have ho : ordered b n = true :=
    Bool.and_eq_true_iff.mpr ⟨hsize, Bool.and_eq_true_iff.mpr
      ⟨(allBelow_iff _ _).mpr (fun j hj =>
        if h : j = n then h.symm ▸ hk else (hc j (by omega)).1),
       (allBelow_iff _ _).mpr (fun j hj => (hc j hj).2.1)⟩⟩
  fun t ht z hz pos _ =>
    have posD : 0 < (d.den:ℝ) := Nat.cast_pos.mpr hd
    have lo : ((x (get b 0):ℝ)-1024)*d.den ≤ 1024*d.start := by exact_mod_cast hl
    have hi : 1024*((d.start:ℝ)+d.step) ≤ ((x (get b n):ℝ)-1024)*d.den := by exact_mod_cast hu
    have h1 : (x (get b 0):ℝ) ≤ 1024*t+1024 :=
      le_of_mul_le_mul_right (by linarith only [lo,ht.1]) posD
    have h2 : 1024*t+1024 ≤ x (get b n) :=
      le_of_mul_le_mul_right (by linarith only [hi,ht.2]) posD
    let ⟨i,hi',ha,hb⟩ := bracket b _ h1 n hn h2
    let ⟨_,hcheck⟩ := (hc i hi').2.2
    quick_segment hp hcheck ha hb (ordered.bound ho hz pos hi'.le)
      (ordered.bound ho hz pos hi')

end T22.Rank.Direct.Curve
