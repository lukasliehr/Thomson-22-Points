import T22.RankPower
import T22.RankJumps
import CAP.UniPos.PolySound

/-! Each pair of adjacent knots is checked independently. The transform
tests the entire closed interval at once in 480-bit lanes. -/
noncomputable section
namespace T22.Rank.Direct.Curve
open CAP CAP.UniPos CAP.Enum Finset Scalar Bank

def params : PParams := ⟨9,320,320,480,0,0,0⟩

def pack (f : ℕ → ℤ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i n =>
    Nat.add n (Nat.shiftLeft ((f i + 2^319).toNat) (Nat.mul i 320))) 10

def minus (p : Power) (u v : ℕ) : ℕ → ℤ
  | 0 => -(p.d:ℤ)*(y u*x v - y v*x u)
  | 1 => -(p.d:ℤ)*(y v - y u)
  | _ => 0

def coeff (p : Power) (u v k : ℕ) :=
  ((x v:ℤ)-x u)*p.coeff k + minus p u v k

def check (p : Power) (u v : ℕ) (cuts : List ℕ) : Bool :=
  let c := coeff p u v
  let z := pack c
  Nat.blt (x u) (x v) &&
   (allBelow (fun k => coefZG params z k == c k) 10 &&
    checkPoly params z (x u) (cuts ++ [x v]))

theorem eval_coeff (p : Power) (u v : ℕ) (w : ℝ) :
    eval9 (coeff p u v) w =
      ((x v:ℝ)-x u)*eval9 p.coeff w -
      p.d*((y u:ℝ)*(x v-w) + (y v:ℝ)*(w-x u)) :=
  have hv : eval9 (coeff p u v) w =
      ((x v:ℝ)-x u)*eval9 p.coeff w + eval9 (minus p u v) w := by
    simp only [eval9, coeff, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hm : eval9 (minus p u v) w =
     -(p.d:ℝ)*((y u:ℝ)*(x v-w) + y v*(w-x u)) := by
    simp [eval9, minus, sum_range_succ]
    ring
  by rw [hv,hm]; ring

private theorem last (l : List ℕ) (n m : ℕ) : lastCut n (l ++ [m]) = m := by
  induction l generalizing n with
  | nil => rfl
  | cons k l ih => exact ih k

variable {u v : ℕ} {p : Power} {l : List ℕ}

theorem check_sound (hc : check p u v l = true) {w : ℝ}
    (ha : (x u:ℝ) ≤ w) (hb : w ≤ x v) : 0 ≤ eval9 (coeff p u v) w :=
  let ⟨_,e⟩ := Bool.and_eq_true_iff.mp hc
  let ⟨he,hp⟩ := Bool.and_eq_true_iff.mp e
  have hs : pEvalG params (pack (coeff p u v)) w = eval9 (coeff p u v) w :=
    sum_congr rfl fun i hi => by rw [eq_of_beq ((allBelow_iff _ _).mp he i (mem_range.mp hi))]
  (checkPoly_sound _ _ _ _ hp _ (by simpa [params] using ha)
     (by rw [last]; simpa [params] using hb)).1.trans_eq hs

def above (m z w : ℕ) :=
   (m:ℤ) - offset ≤ y w + 32*((z:ℤ)-Bin.biasZ)*((x w:ℤ)-1024)

def support (k : Kind) (a m z : ℕ) (t : ℝ) :=
  ((m:ℝ)-offset)/2^38 ≤ (a:ℝ) * amount k t - t^2 + 2 * (((z:ℝ)-Bin.biasZ)/2^24 * t)

theorem segment {k : Kind} {a m z : ℕ} {t : ℝ} (ht : p.test k a = true)
    (hc : check p u v l = true) (ha : (x u:ℝ) ≤ 1024*t+1024)
    (hb : 1024*t+1024 ≤ x v) (h1 : above m z u) (h2 : above m z v) : support k a m z t :=
  have hn : (x u:ℝ) < x v := Nat.cast_lt.mpr (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hc).1)
  have hd : 0 < (p.d:ℝ) := Nat.cast_pos.mpr (Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp ht).1)
  have he := check_sound hc ha hb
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

end T22.Rank.Direct.Curve
