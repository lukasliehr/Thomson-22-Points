import T22.RankSegment

/-! The initial and final knots enclose the required product interval.
At least one consecutive pair always contains the given product. -/
noncomputable section
namespace T22.Rank.Direct.Curve
open CAP CAP.Enum Scalar Bank

abbrev Splits := List (ℕ × List ℕ)
def extra (i : ℕ) : Splits → List ℕ
  | [] => []
  | (j,l)::s => if Nat.beq i j then l else extra i s

def start (b : ℕ) (k : Kind) :=
  decide (((x (get b 0):ℤ)-1024)*k.interval.den ≤ 1024*k.interval.start)

def finish (b n : ℕ) (k : Kind) :=
  decide (1024*(k.interval.start+k.interval.step) ≤
    ((x (get b n):ℤ)-1024)*k.interval.den)

def tests (b n : ℕ) (p : Power) (s : Splits) :=
  allBelow (fun i => check p (get b i) (get b (i+1)) (extra i s)) n

def valid (b n : ℕ) (p : Power) (s : Splits) (k : Kind) (a : ℕ) :=
  Nat.ble 1 n && (Nat.ble 1 k.interval.den &&
  (start b k && (finish b n k &&
  (p.test k a && (ordered b n && tests b n p s)))))

variable {k : Kind} {b n a : ℕ} {p : Power} {s : Splits}

theorem bounds (h0 : 0 < k.interval.den) (hl : start b k = true) (hu : finish b n k = true)
    {t : ℝ} (ht : k.contains t) :
    (x (get b 0):ℝ) ≤ 1024*t+1024 ∧ 1024*t+1024 ≤ x (get b n) :=
  have hd := (Nat.cast_pos.mpr h0 : 0 < (k.interval.den:ℝ))
  have lo : ((x (get b 0):ℝ)-1024)*k.interval.den ≤ 1024*k.interval.start := by
    unfold start at hl
    exact_mod_cast of_decide_eq_true hl
  have hi : 1024*((k.interval.start:ℝ)+k.interval.step) ≤
     ((x (get b n):ℝ)-1024)*k.interval.den := by
    unfold finish at hu
    exact_mod_cast of_decide_eq_true hu
  ⟨le_of_mul_le_mul_right (by linarith only [lo, ht.1]) hd,
    le_of_mul_le_mul_right (by linarith only [hi, ht.2]) hd⟩

theorem bracket (b : ℕ) (w : ℝ) (hl : (x (get b 0):ℝ) ≤ w) :
    ∀ n : ℕ, 0 < n → w ≤ x (get b n) →
    ∃ i < n, (x (get b i):ℝ) ≤ w ∧ w ≤ x (get b (i+1))
  | 0, h0, _ => False.elim ((Nat.lt_irrefl _) h0)
  | 1, _, hu => ⟨0, by decide, hl, hu⟩
  | n+2, _, hu =>
    if h : w ≤ x (get b (n+1)) then
      let ⟨i,hi,hc⟩ := bracket b w hl (n+1) (Nat.succ_pos _) h
      ⟨i,Nat.lt_succ_of_lt hi,hc⟩
    else ⟨n+1, Nat.lt_succ_self _, le_of_not_ge h,hu⟩

def guarantee (k : Kind) (a b : ℕ) : Prop :=
  ∀ t : ℝ, k.contains t → ∀ z : ℕ, z < 2^32 →
    ∀ pos : ℕ, pos < 1024 → support k a (bid z (get b pos)) z t

theorem sound (h : valid b n p s k a = true) : guarantee k a b :=
  have hv : 0 < n ∧ 0 < k.interval.den ∧ start b k = true ∧ finish b n k = true ∧
      p.test k a = true ∧ ordered b n = true ∧ tests b n p s = true := by
    simp only [valid,Bool.and_eq_true,Nat.ble_eq] at h
    exact h
  let ⟨hn,hd,hl,hu,hp,ho,hs⟩ := hv
  fun t ht z hz pos _ =>
    let ⟨ha,hb⟩ := bounds hd hl hu ht
    let ⟨i,hi,h1,h2⟩ := bracket b _ ha n hn hb
    segment hp ((allBelow_iff _ _).mp hs i hi) h1 h2
      (ordered.bound ho hz pos hi.le) (ordered.bound ho hz pos hi)

end T22.Rank.Direct.Curve
