import T22.RankTiltPower

noncomputable section
namespace T22.Rank.Direct.Tilted
open CAP CAP.Enum CAP.UniPos Bank Finset Curve
variable {u v : ℕ} {p : Power} {l : List ℕ}

def support (k : Kind) (a m z : ℕ) (t : ℝ) :=
  ((m:ℝ)-offset)/2^38 ≤ (a:ℝ)*amount k t - t^2 + 2 * (((z:ℝ)-Bin.biasZ)/2^24 * t)

def guarantee (k : Kind) (a b : ℕ) : Prop :=
  ∀ t : ℝ, k.v.contains t → ∀ z : ℕ, z < 2^32 →
    ∀ pos : ℕ, pos < 1024 → support k a (bid z (get b pos)) z t

theorem quick_segment {k : Kind} {a m z : ℕ} {t : ℝ} (ht : powerTest p k a = true)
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
    rw [eval_coeff, powerSound ht] at he
    exact le_of_mul_le_mul_left (by linarith only [he]) hd
  by
    unfold support
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hn)
    linarith only [hg, mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hb),
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha)]

def qValid (b n : ℕ) (p : Power) (s : Splits) (k : Kind) (a : ℕ) :=
  Nat.ble 1 n && (Nat.ble 1 k.v.interval.den &&
  (start b k.v && (finish b n k.v &&
  (powerTest p k a && (ordered b n && qTests b n p s)))))

variable {k : Kind} {b n a : ℕ} {p : Power} {s : Splits}

theorem quick (h : qValid b n p s k a = true) : guarantee k a b :=
  have hv : 0 < n ∧ 0 < k.v.interval.den ∧ start b k.v = true ∧ finish b n k.v = true ∧
      powerTest p k a = true ∧ ordered b n = true ∧ qTests b n p s = true := by
    simp only [qValid,Bool.and_eq_true,Nat.ble_eq] at h
    exact h
  let ⟨hn,hd,hl,hu,hp,ho,hs⟩ := hv
  fun t ht z hz pos _ =>
    let ⟨ha,hb⟩ := bounds hd hl hu ht
    let ⟨i,hi,h1,h2⟩ := bracket b _ ha n hn hb
    quick_segment hp ((allBelow_iff _ _).mp hs i hi) h1 h2
      (ordered.bound ho hz pos hi.le) (ordered.bound ho hz pos hi)

end T22.Rank.Direct.Tilted
