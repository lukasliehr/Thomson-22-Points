import T22.LocalStrongFastBern

/-! Soundness of the unsigned exact tests for the degree-seven table. -/
namespace T22.Packed.Bern
open CAP CAP.Enum
noncomputable section

set_option maxHeartbeats 800000 in
private theorem entry_aux {P N d y : ℕ}
    (h : (Nat.ble (y*d+(N <<< 26)) ((P <<< 26)+(d <<< 28)) &&
      Nat.ble ((P <<< 26)+(d <<< 28)) (y*d+(N <<< 26)+d)) = true) :
    ((y : ℤ) - 2^28) * d ≤ 2^26 * ((P:ℤ) - N) ∧
    2^26 * ((P:ℤ) - N) ≤ ((y : ℤ) - 2^28 + 1)*d :=
  let l := y*d + N * 2^26
  let r := P * 2^26 + d * 2^28
  have he : l ≤ r ∧ r ≤ l+d := by
    simp only [Nat.shiftLeft_eq, Bool.and_eq_true,Nat.ble_eq] at h
    exact h
  have hl := Int.ofNat_le.mpr he.1
  have hr := Int.ofNat_le.mpr he.2
  by
    simp only [l,r,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
      Nat.cast_ofNat] at hl hr
    constructor <;> linarith only [hl,hr]

theorem entry_sound {a b i d p y : ℕ} (h : cutEntry a b i d p y = true) :
    ((y : ℤ) - 2^28) * d ≤ 2^26 * ((pos a b i p:ℤ) - neg a b i p) ∧
    2^26 * ((pos a b i p:ℤ) - neg a b i p) ≤ ((y : ℤ) - 2^28 + 1)*d :=
  entry_aux (P := pos a b i p) (N := neg a b i p) h

theorem key_bound : ∀ k, lookup k < 8 := by decide +kernel

theorem segment_ok {cs : ℕ → ℕ} {s a b : ℕ} (h : cutSegment cs s a b = true) :
    checkSegment (coeffs cs) s a b = true := by
  simp only [cutSegment,Bool.and_eq_true,Nat.blt_eq] at h
  simp only [checkSegment,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨Int.ofNat_lt.mpr h.1.1,Int.ofNat_lt.mpr h.1.2⟩,fun i => ?_⟩
  have hi : Nat.blt 0 (denN a b i) = true ∧
      allBelow (fun p => cutEntry a b i (denN a b i) p (slot 64 (cs p) (Nat.add i s))) 8 = true :=
    Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp h.2 i i.isLt)
  rw [← denN_eq]
  refine ⟨Int.ofNat_lt.mpr (Nat.blt_eq.mp hi.1),fun k => ?_⟩
  rw [← entries]
  exact entry_sound ((allBelow_iff _ _).mp hi.2 (lookup k) (key_bound k))

theorem pt_eq {x y : ℕ} (h : x ≤ y) (m s : ℕ) :
    (pt m x y s : ℤ) = endpoint m x y s := by
  change ((64*x+(y-x)*(64/m)*s : ℕ):ℤ) = _
  simp only [endpoint,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_ofNat]

theorem rows_ok {cs : ℕ → ℕ} {m x y : ℕ} (h : cutRows cs m x y = true) :
    checkRows m (coeffs cs) x y = true :=
  let hx := Bool.and_eq_true_iff.mp h
  have hy := Nat.ble_eq.mp hx.1
  decide_eq_true fun i => by
    simpa only [pt_eq hy] using! segment_ok ((allBelow_iff _ _).mp hx.2 i i.isLt)

end
end T22.Packed.Bern
