import T22.DirectRow

/-! Exact, simultaneous signed Gram columns for all 22 vertices.
The 32-bit signed offset is subtracted before extracting a digit. -/
noncomputable section
namespace T22.Rank.Direct.Row
open CAP CAP.PSD Finset Fast
set_option exponentiation.threshold 20000

def spread (x k : ℕ) :=
  let y := flip (u x k)
  let full := Nat.mul 3556769792 (ones stride 22)
  let neg := Nat.mul 8192 (Nat.add (grasp (Nat.mul x (ones w 21)))
      (Nat.mul (dotP w 21 y (ones w 21)) (ones stride 22)))
  Nat.sub (Nat.add (grasp (Nat.mul x (revP w y 21))) full) neg

theorem one_ok : Good 21 (ones w 21) := by
  have hm := colOk_sound w 21 14 (ones w 21) (by decide) (by decide) (by decide +kernel)
  exact ⟨hm.1, fun k hk => (hm.2 k hk).le.trans_eq (by decide)⟩

theorem sums {x : ℕ} (hv : valid x = true) (hx : x < 2^(w*462)) :
    grasp (x * ones w 21) = packSum stride 22 (fun i => dotP w 21 (u x i) (ones w 21)) := by
  have hr : revP w (ones w 21) 21 = ones w 21 := by decide +kernel
  simpa only [hr] using all_rows hv hx one_ok

theorem charge {x y : ℕ} (hx : Good 21 x) (hy : Good 21 y) :
    8192 * (dotP w 21 x (ones w 21) + dotP w 21 y (ones w 21)) ≤
      dotP w 21 x (revP w y 21) + 3556769792 := by
  have he := (abs_lt.mp (product_bound hx hy (by decide))).1
  rw [product_eq hx hy (by decide) (by decide)] at he
  unfold c Bin.biasZ at he
  omega

theorem spread_eq {x : ℕ} (hv : valid x = true) (hx : x < 2^(w*462))
    {k : ℕ} (hk : k < 22) :
    spread x k = packSum stride 22 (fun i => value x i k) := by
  have hy := good_flip (row_ok hv hk)
  simp only [spread,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,sums hv hx,all_rows hv hx hy,
    ones_eq stride 22 stride_pos]
  rw [← packSum_const,← packSum_const,← packSum_add,← packSum_add,← packSum_mul,
    packSum_sub _ _ _ _ (fun j hj => charge (row_ok hv hj) hy)]
  rfl

theorem digit_eq {x : ℕ} (hv : valid x = true) (hx : x < 2^(w*462))
    {i j : ℕ} (hi : i < 22) (hj : j < 22) :
    slot stride (spread x j) i = value x i j := by
  have ht (k : ℕ) (hk : k < 22) : value x k j < 2^stride :=
    lt_trans (code_lt (row_ok hv hk) (good_flip (row_ok hv hj)) (by decide) (by decide))
      (by decide)
  rw [spread_eq hv hx hj,slot_packSum _ _ _ ht _ hi]

end T22.Rank.Direct.Row
