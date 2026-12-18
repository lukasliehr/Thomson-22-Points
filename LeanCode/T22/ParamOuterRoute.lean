import T22.ParamOuterRows

/-! Projecting all edge norms into the 22 × 22 array. The accumulator
uses 48-bit slots. Even if all 484 ordered pairs send their largest
33-bit value to the same address, the sum remains inside its slot. -/
noncomputable section
namespace T22.Price.Chart.Nonedge.Input
open CAP Rank Rank.Labels Replay Finset
set_option maxHeartbeats 1500000

theorem square_eq (f : Couplings) (i j : Label) (k : Fin 3) :
    (square f i j k:ℤ) = (coord f i j k)^2 := by
  let x := slot 34 (f k) (ij i j)
  have e : (x-8589934592)+(8589934592-x) = (coord f i j k).natAbs := by
    unfold coord
    dsimp [x]
    omega
  simp only [square,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,show slot 34 (f k) (ij i j) = x from rfl,
    e,Nat.cast_pow,Int.natCast_natAbs,← sq,sq_abs]

theorem norm_sound {f : Couplings} {w : ℕ} {i j : Label} (h : normOK f w i j = true) :
    coord f i j 0 ^ 2 + coord f i j 1 ^ 2 + coord f i j 2 ^ 2 ≤ (normAt w i j:ℤ)^2 := by
  have e := (Nat.cast_le (α := ℤ)).mpr (Nat.ble_eq.mp h)
  simpa only [Nat.add_eq,Nat.mul_eq,Nat.cast_add,Nat.cast_pow,square_eq,← sq] using e

def sent (q : ℕ) (n : Input) (w h : ℕ) :=
  ∑ i : Label, ∑ j : Label,
    if Nat.blt i.val j.val && edge q i j then
      if addr n i j = h then normAt w i j else 0
    else 0

theorem small (q : ℕ) (n : Input) (w h : ℕ) : sent q n w h < 2^48 := by
  refine lt_of_le_of_lt (b := ∑ _ : Label, ∑ _ : Label, (2:ℕ)^33) ?_ (by norm_num [Label])
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  split_ifs
  · exact (slot_lt _ _ _).le
  all_goals exact Nat.zero_le _

theorem ij_lt (i j : Label) : ij i j < 484 := by
  simp only [ij,Nat.add_eq,Nat.mul_eq]
  omega

theorem ij_inj (a b i j : Label) : ij a b = ij i j ↔ a = i ∧ b = j := by
  simp only [ij,Nat.add_eq,Nat.mul_eq,Fin.ext_iff]
  omega

theorem word (q : ℕ) (n : Input) (w : ℕ) : packSum 48 484 (sent q n w) = route q n w := by
  unfold sent route
  simp only [packSum_sum,Lanes.add_spec]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have ha : addr n i j < 484 := ij_lt _ _
  by_cases he : (Nat.blt i.val j.val && edge q i j) = true
  · simp only [if_pos he,packSum,Nat.mul_eq]
    rw [sum_eq_single (addr n i j)]
    · rw [if_pos rfl]
      exact (Nat.shiftLeft_eq _ _).symm
    · intro l _ e
      rw [if_neg (Ne.symm e),zero_mul]
    · exact fun e => (e (mem_range.mpr ha)).elim
  · simp [he,packSum]

theorem route_eq (q : ℕ) (n : Input) (w : ℕ) (i j : Label)
    (α : Label → ℝ) (β : Pairs) (τ : Transfer) :
    sumTo q (n.plan α β τ) (normAt w) i j = totalAt (route q n w) i j := by
  rw [totalAt,←word,slot_packSum _ _ _ (fun h _ => small q n w h) _ (ij_lt i j)]
  unfold sumTo pairs sent
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [addr,ij_inj,plan,Bool.and_eq_true,Nat.blt_eq]
  change (if a.val < b.val then _ else _) = _
  by_cases h₀ : a.val < b.val <;> by_cases h₁ : edge q a b = true <;> simp [h₀,h₁]

variable {q : ℕ} {n : Input}

theorem correct (h : valid q n = true) (α : Label → ℝ) (β : Pairs) (τ : Transfer) :
    n.table.Correct q (n.plan α β τ) := by
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  have ha := (Bool.and_eq_true_iff.mp hh.1).2
  have hb := hh.2
  constructor
  · refine routes_of_int (u := coord n.a) (v := coord n.b) (a := normAt n.na) (b := normAt n.nb)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ e he => norm_sound (edge_check h e he).2.2.2.2.1)
      (fun _ _ e he => norm_sound (edge_check h e he).2.2.2.2.2) ?_ ?_
    · intro i j _ _
      rw [route_eq,Nat.beq_eq.mp ha]
      exact le_rfl
    · intro i j _ _
      rw [route_eq,Nat.beq_eq.mp hb]
      exact le_rfl
  · exact fun _ _ e he z hz => rows h e he z hz
  · exact fun i j _ _ z _ => (Price.cost_scaled _ i j z).le

theorem outer (h : valid q n = true) (α : Label → ℝ) (β : Pairs) (τ : Transfer) :
    Outer q (n.plan α β τ) :=
  (correct h α β τ).outer

end T22.Price.Chart.Nonedge.Input
#print axioms T22.Price.Chart.Nonedge.Input.outer
#print axioms T22.Price.Chart.Nonedge.Input.points
