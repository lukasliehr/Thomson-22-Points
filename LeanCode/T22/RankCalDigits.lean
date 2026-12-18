import T22.RankCalFast

/-! In the range 0 ≤ a,b ≤ 2^36, the total mass of the monomial coefficients
is at most 2^703. A 768-bit slot therefore recovers each coefficient exactly. -/
noncomputable section
namespace T22.Price.Cal.Coeff
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024
open T22.Price.Cal.Core Finset CAP

def Hom (a b i : ℕ) (f : ℕ → ℤ) :=
  ∀ x y : ℝ, (∑ j : J, wt x y j * (f j:ℝ)) =
      ((a:ℝ)*x + b*y)^i * (x+y)^(19-i)

variable {a b i : ℕ} {f : ℕ → ℤ}

theorem read (h : Hom a b i f) (hn : ∀ j, 0 ≤ f j) (r : ℕ) :
    (∑ j ∈ range 20, (f j).toNat * r^j) = (a + b*r)^i * (1+r)^(19-i) :=
  have ones (j : J) : wt 1 r j = (r:ℝ)^j.val := by simp [wt]
  have ht := h 1 r
  have he : (∑ j : J, ((f j).toNat : ℝ) * r^j.val) = ((a:ℝ)+b*r)^i*(1+r:ℝ)^(19-i) :=
    (sum_congr (s₁ := (univ : Finset J)) rfl fun j _ =>
      show ((f j).toNat:ℝ) * r^j.val = wt 1 r j * (f j:ℝ) from by
        rw [ones, ← Int.cast_natCast, Int.toNat_of_nonneg (hn _), mul_comm]).trans
      (by simpa only [mul_one] using ht)
  have hz : (∑ j ∈ range 20, ((f j).toNat : ℝ) * r^j) = ((a:ℝ)+b*r)^i*(1+r:ℝ)^(19-i) :=
    (Fin.sum_univ_eq_sum_range (fun j => ((f j).toNat:ℝ) * r^j) 20).symm.trans he
  by exact_mod_cast hz

theorem unpack (h : Hom a b i f) (hn : ∀ j, 0 ≤ f j)
    (ha : a ≤ 2^36) (hb : b ≤ 2^36) (hi : i ≤ 19) (j : J) :
    (digit a b i j : ℤ) = f j :=
  let g := fun k => (f k).toNat
  have bound (k : ℕ) (hk : k < 20) : g k < 2^768 :=
    calc
      _ ≤ ∑ t ∈ range 20, g t * 1^t :=
        (show g k = g k * 1^k by simp).trans_le
          (single_le_sum (f := fun t => g t * 1^t) (fun _ _ => Nat.zero_le _) (mem_range.mpr hk))
      _ = (a + b*1)^i * (1+1)^(19-i) := read h hn 1
      _ ≤ (2^37)^i * (2^37)^(19-i) := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by decide) _)
      _ = (2^37)^19 := (pow_add (2^37:ℕ) i (19-i)).symm.trans
          (congrArg ((2^37:ℕ)^·) (Nat.add_sub_of_le hi))
      _ < _ := by decide +kernel
  have hgen (w : ℕ) : packSum w 20 g =
      (a + (b <<< w))^i * ((1 <<< w) + 1)^(19-i) :=
    by simpa only [packSum, g, Nat.shiftLeft_eq, pow_mul, one_mul, add_comm (1:ℕ)] using!
      (read h hn (2^w))
  have hp : packSum 768 20 g = packedMon a b i := hgen 768
  have hs := slot_packSum 768 20 g bound j.val j.isLt
  by simpa only [digit,hp,g,Int.toNat_of_nonneg (hn _)] using congrArg (fun n : ℕ => (n:ℤ)) hs

end T22.Price.Cal.Coeff
