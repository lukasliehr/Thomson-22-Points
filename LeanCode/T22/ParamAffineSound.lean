import T22.ParamAffineWidths

/-! The slope biases are added to the input column once. The affine
predictions then have natural-valued slots on both sides. -/
noncomputable section
namespace T22.Price.Chart.Affine
open CAP CAP.Enum
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 16000
set_option maxRecDepth 20000

def forecast (l a b c n : ℕ) :=
  l + (a * coordX n + b * coordY n + c * coordZ n)
def raised (x n : ℕ) :=
  slot 64 x n + 2097152 * (coordX n + coordY n + coordZ n)

theorem index_bounds {n : ℕ} (h : n < 216) :
    coordX n ≤ 5 ∧ coordY n ≤ 5 ∧ coordZ n ≤ 5 := by
  unfold coordX coordY coordZ
  omega

theorem packed_forecast (l a b c : ℕ) :
    packSum 64 216 (forecast l a b c) =
      Nat.add (Nat.mul l (ones 64 216))
        (Nat.add (Nat.add (Nat.mul a axisX) (Nat.mul b axisY)) (Nat.mul c axisZ)) := by
  unfold forecast
  simp only [Nat.add_eq,Nat.mul_eq,packSum_add,packSum_const 64 216 l,packSum_mul,
    packedX,packedY,packedZ,← ones_eq 64 216 (by decide)]

theorem packed_raised {x : ℕ} (hx : x < 2^(64*216)) :
    packSum 64 216 (raised x) = Nat.add x shift := by
  unfold raised shift
  simp only [Nat.add_eq,Nat.mul_eq,packSum_add,packSum_mul,packedX,packedY,packedZ,
    packSum_slot _ _ _ hx]

theorem narrow {x l h a b c : ℕ} (hx : x < 2^(64*216)) (hc : within x l h a b c = true) :
    ∀ n < 216, slot 64 x n < 2^29 :=
  slots_lt_of_and_hi 64 29 216 (slot 64 x) (by decide) (fun _ _ => slot_lt _ _ _)
    (by rw [packSum_slot _ _ _ hx, ← ones_eq _ _ (by decide)]
        exact Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hc).1)

theorem below {x l h a b c : ℕ}
    (hx : x < 2^(64*216)) (hl : l < 2^29) (hh : h < 2^29)
    (ha : a < 2^22) (hb : b < 2^22) (hc : c < 2^22) (ok : within x l h a b c = true)
    (n : ℕ) (hn : n < 216) :
    forecast l a b c n ≤ raised x n ∧ raised x n ≤ forecast h a b c n := by
  have hv (l : ℕ) (hl : l < 2^29) : ∀ j < 216, forecast l a b c j < 2^(64-1) := by
    intro j hj
    obtain ⟨hu,hw,ht⟩ := index_bounds hj
    have h₁ := Nat.mul_le_mul ha.le hu
    have h₂ := Nat.mul_le_mul hb.le hw
    have h₃ := Nat.mul_le_mul hc.le ht
    unfold forecast
    omega
  have hr (j : ℕ) (hj : j < 216) : raised x j < 2^(64-1) := by
    obtain ⟨hu,hw,ht⟩ := index_bounds hj
    have hlane := narrow hx ok j hj
    unfold raised
    omega
  have hf {α : Type} (z : ℕ) (f : ℕ → α) : frcN z f = f z := rfl
  simp only [within,hf,Bool.and_eq_true] at ok
  constructor
  · exact UniPos.geTest_sound 64 216 (raised x) (forecast l a b c) (by decide) hr (hv _ hl)
      (by rw [packed_raised hx,packed_forecast]; exact ok.2.1) n hn
  · exact UniPos.geTest_sound 64 216 (forecast h a b c) (raised x) (by decide) (hv _ hh) hr
      (by rw [packed_raised hx,packed_forecast]; exact ok.2.2) n hn

theorem signs {w : Bool} {n : ℕ} {r : Fin 12} (hn : n < count w)
    (ok : test w n r = true) (a b c : Fin 6) :
    let v := ((slot 64 (raw w r n) (36*a.val+6*b.val+c.val) : ℤ) - 2^28)
      - a.val * val w r 2 n - b.val * val w r 3 n - c.val * val w r 4 n
    val w r 0 n ≤ v ∧ v ≤ val w r 1 n := by
  let i := 36*a.val+6*b.val+c.val
  have hi : i < 216 := by unfold i; omega
  have he : coordX i = a.val := by unfold coordX i; omega
  have hf : coordY i = b.val := by unfold coordY i; omega
  have hg : coordZ i = c.val := by unfold coordZ i; omega
  have hu (k : Fin 5) : entry w r k n < 2*base k := (widths w r k).2 _ hn
  have bd := below (x := raw w r n) (by exact slot_lt _ _ _) (hu 0) (hu 1) (hu 2) (hu 3)
    (hu 4) ok i hi
  have ha := (Nat.cast_le (α := ℤ)).mpr bd.1
  have hb := (Nat.cast_le (α := ℤ)).mpr bd.2
  simp only [forecast,raised,he,hf,hg,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ha hb
  have hl : base 0 = 268435456 := rfl
  have hh : base 1 = 268435456 := rfl
  have hx : base 2 = 2097152 := rfl
  have hy : base 3 = 2097152 := rfl
  have hz : base 4 = 2097152 := rfl
  simp only [val,hl,hh,hx,hy,hz,Nat.cast_ofNat]
  unfold entry i at ha hb
  constructor <;> linarith only [ha,hb]

end T22.Price.Chart.Affine
