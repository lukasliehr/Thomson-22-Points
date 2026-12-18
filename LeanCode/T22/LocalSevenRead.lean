import T22.LocalSevenSize
import T22.LocalSevenPacked
import T22.LocalSevenCells

/-! The residual of each integer polynomial check is in range before
the high-bit test. No cross-lane carry may change its sign. -/
noncomputable section
namespace T22.Seven
open CAP Finset Price.Chart.Fit

set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
variable {l : List Term} {d w : Bool} {i j k : ℕ}

theorem small {r : Bool} (hi : i < count w r) : Small (ray w r i) :=
  fun n h a => band_ok hi ⟨n,Nat.lt_succ_of_le h⟩ a

private theorem room (d : Bool) (t r : ℤ)
    (h₁ : |t| ≤ 2^68) (h₂ : r.natAbs ≤ 2^60*(1000*M^5)) :
    0 ≤ (bias:ℤ) + (D:ℤ) * t - ((weight d:ℤ)*U)*r ∧
    (bias:ℤ) + (D:ℤ) * t - ((weight d:ℤ)*U)*r < (2:ℤ)^256 := by
  have hL : |(D:ℤ)*t| ≤ (D:ℤ)*2^68 := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
    exact mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg _)
  have hR : |((weight d:ℤ)*U)*r| ≤ ((weight d:ℤ)*U)*((2^60*(1000*M^5):ℕ):ℤ) := by
    have h0 : (0:ℤ) ≤ (weight d:ℤ)*U := mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rw [abs_mul,abs_of_nonneg h0,←Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h₂) h0
  have hsum := (abs_sub _ _).trans (add_le_add hL hR)
  have hc : (D:ℤ)*2^68 + ((weight d:ℤ)*U)*((2^60*(1000*M^5):ℕ):ℤ) < (bias:ℤ) := by
    cases d <;> decide +kernel
  have hh := abs_lt.mp (hsum.trans_lt hc)
  have htop : (2:ℤ)^256 = (bias:ℤ) + bias := by decide +kernel
  rw [htop,add_sub_assoc]
  exact ⟨by linarith only [hh.1],add_lt_add_right hh.2 _⟩

theorem bounded (d : Bool) (hl : legal l = true)
    (hi : i < count w false) (hj : j < count false w) (hk : k < count false w)
    (a b c : Fin 6) : 0 ≤ signal d w l i j k a b c ∧ signal d w l i j k a b c < 2^256 := by
  exact room d _ _ (amount_bound d w i j k a b c)
    ((pred_bound (small hi) (small hj) (small hk) (legal_eq hl).1 a b c).trans
      (Nat.mul_le_mul_right _ (legal_eq hl).2))

def unpack (f : Tape ℤ) (n : ℕ) :=
  f (Fin.ofNat 6 (n/36)) (Fin.ofNat 6 (n/6)) (Fin.ofNat 6 n)

theorem packed_at (f : Tape ℤ) (a b c : Fin 6) :
    unpack f (Side.addr a b c) = f a b c := by
  have ha : Fin.ofNat 6 (Side.addr a b c / 36) = a := by apply Fin.ext; simp [Fin.ofNat,Side.addr]; omega
  have hb : Fin.ofNat 6 (Side.addr a b c / 6) = b := by apply Fin.ext; simp [Fin.ofNat,Side.addr]; omega
  have hc : Fin.ofNat 6 (Side.addr a b c) = c := by apply Fin.ext; simp [Fin.ofNat,Side.addr]; omega
  rw [unpack,ha,hb,hc]

theorem min_digit {f : Tape ℤ} (hf : ∀ a b c, 0 ≤ f a b c ∧ f a b c < 2^256)
    (h : Nat.beq (Nat.land (encode f).toNat ceilingBits) ceilingBits = true)
    (a b c : Fin 6) : (bias:ℤ) ≤ f a b c := by
  let F := fun n => (unpack f n).toNat
  have hs : ∀ n, n < 216 → F n < 2^256 :=
    fun n _ => by
      have hn : unpack f n < 2^256 := (hf _ _ _).2
      dsimp only [F]; omega
  have hu (i j k : Fin 6) : ((F (Side.addr i j k)):ℤ) = f i j k := by
    dsimp only [F]
    rw [packed_at,Int.toNat_of_nonneg (hf i j k).1]
  have eq : (encode f).toNat = packSum 256 216 F := by
    have en := enc_nat F
    simp only [hu] at en
    rw [←en,Int.toNat_natCast]
  have hc := Nat.beq_eq.mp h
  rw [eq,ceilingBits,Nat.mul_eq,full,ones_eq _ _ (by decide)] at hc
  have hb := slots_bounds_of_and_hi 256 255 216 bias F (by decide) (by decide) hs
    (by rw [show 2^256 - 2^255 = bias from by decide]; exact hc)
    (Side.addr a b c) (by unfold Side.addr;omega)
  exact (Int.ofNat_le.mpr hb.1).trans_eq (hu a b c)

theorem sign (hl : legal l = true) (hi : i < count w false)
    (hj : j < count false w) (hk : k < count false w)
    (ok : check d w l i j k = true) (a b c : Fin 6) :
    ((weight d:ℤ)*U) * predicted (ray w false i) (ray false w j) (ray false w k) l a b c ≤
      (D:ℤ)*amount d w i j k a b c := by
  rw [check,code_eq] at ok
  have h := min_digit (bounded d hl hi hj hk) ok a b c
  unfold signal at h
  linarith only [h]

end T22.Seven
