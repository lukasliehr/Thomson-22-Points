import T22.SplitLaneJumps

/-! Sum the threshold counts against their signed jumps. Unused
thresholds have zero increment and skip the matrix evaluation. -/
noncomputable section
namespace T22.Split.Lanes
open CAP T22.Rank T22.Rank.Labels Layers Finset
set_option maxRecDepth 4000
set_option maxHeartbeats 10000000

def one (z k : ℕ) := save (jump k) fun w =>
  if Nat.beq w 0 then 0 else Nat.mul (countGE z k) w

def charge (z : ℕ) := Terminal.sumNat (one z) 450

theorem one_eq (z k : ℕ) : one z k = countGE z k * jump k := by
  simp only [one,save_eq]
  split
  · rename_i h
    rw [Nat.beq_eq.mp h,mul_zero]
  · rfl

theorem charge_eq (z : ℕ) : charge z = ∑ k ∈ range 450, countGE z k * jump k := by
  rw [charge,Terminal.sumNat_eq,Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => one_eq _ k

theorem single {q : Graph} (hd : ∀ i, degree q i ≤ 8) {k : ℕ} (hk : k < 450) :
    (countGE (plane (code q)) k : ℤ) * value (jump k) =
      pairs (fun i j => if k ≤ code q i j then value (jump k) else 0) := by
  rw [countGE_eq (small hd) hk,pairs,pairs]
  simp only [Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp

theorem lower {q : Graph} (hd : ∀ i, degree q i ≤ 8) :
    value (charge (plane (code q))) ≤ pairs (Scalar.entry q) := by
  rw [charge_eq]
  refine (sum_lower _ _).trans ?_
  refine (sum_le_sum fun k (_ : k ∈ range 450) => mul_lower (countGE (plane (code q)) k) (jump k)).trans_eq ?_
  rw [sum_congr rfl (g:=fun k => pairs (fun i j => if k ≤ code q i j then value (jump k) else 0))
         (fun k hk => single hd (mem_range.mp hk))]
  unfold pairs
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simpa only [if_pos h] using (indicator (small hd i j)).trans (entry_eq hd i j)
  · simp [h]

def floor (q : Graph) :=
  CAP.Enum.allBelow (fun i => Nat.ble 4 (population (slot 22 (matrix q) i))) 22

def enough (w : ℕ) :=
  Nat.blt (Nat.add 14304781 (Nat.shiftRight w 40)) (Nat.land w 1099511627775)

def reject (q : Graph) :=
  floor q && use (bytes (matrix q)) fun z => use (grid z) fun p => use (charge p) enough

theorem enough_ok {w : ℕ} (test : enough w = true) : 14304781 < value w := by
  have h := Nat.blt_eq.mp test
  change 14304781 + (w >>> 40) < (w &&& (2^40-1)) at h
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod] at h
  unfold value
  omega

theorem reject_ok {q : Graph} (h : layout q = true)
    (test : reject q = true) : ExactEndpoint 8 q :=
  fun hd hs =>
    have ok : floor q = true ∧ enough (charge (grid (bytes (matrix q)))) = true := by
      simpa only [reject, use_eq, Bool.and_eq_true] using test
    have h4 : ∀ i, 4 ≤ degree q i := fun i =>
      (Nat.ble_eq.mp ((CAP.Enum.allBelow_iff _ _).mp ok.1 i.val i.isLt)).trans_eq (Terminal.valence h i)
    have low : 14304781 < pairs (Scalar.entry q) :=
      (enough_ok (by simpa only [matrix_eq h h4] using ok.2)).trans_le (lower hd)
    have high : -14304781 + pairs (Scalar.entry q) ≤ 0 := (Scalar.net_eq q).symm.trans_le hs.sign
    False.elim (by omega)

end T22.Split.Lanes
#print axioms T22.Split.Lanes.reject_ok
