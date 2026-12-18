import T22.RefGateLocal

/-! Evaluate the linear form in the insertion indicators once at
consecutive powers of 2^144. Each signed digit has magnitude at most
484 × 5 × 2^128. Thus a zero packed value cancels every edge charge. -/
noncomputable section
namespace T22.Labelled.Seal.Gates
open Finset Rank.Labels

def basis (n m : ℕ) : ℤ := if n = m then 1 else 0

def packed (k : ℕ) : ℤ := 2^(144*k)

variable (g : Gates)

def value (p : Plan) (f : ℕ → ℤ) : ℤ :=
  Rank.total fun i => Rank.total fun j => if i < j then g.charge p f i j else 0

theorem value_eq (p : Plan) (f : ℕ → ℤ) : g.value p f =
    ∑ i, ∑ j, if i < j then g.charge p f i j else 0 := by
  simp only [value,Rank.total_eq]

theorem slotNo_lt (i j : Label) : slotNo i j < 484 :=
  have h₁ := (min i j).isLt
  have h₂ := (max i j).isLt
  by unfold slotNo; omega

theorem price_sum (f : ℕ → ℤ) (i j : Label) :
    g.price f i j = ∑ n ∈ range 484, g.price (basis n) i j * f n :=
  if e : edge g.q i j = true then by
    simp only [price,if_pos e,basis,ite_mul,one_mul,zero_mul,sum_ite_eq',
      mem_range.mpr (slotNo_lt i j),if_true]
  else by simp [price,e]

theorem charge_sum (p : Plan) (f : ℕ → ℤ) (i j : Label) :
    g.charge p f i j = ∑ n ∈ range 484, g.charge p (basis n) i j * f n := by
  by_cases e : edge g.q i j = true
  · simp only [charge,if_pos e,g.price_sum f,mul_sum,mul_assoc]
  · by_cases h : cell p i j = 0
    · simp only [charge,if_neg e,if_pos h,zero_mul,sum_const_zero]
    · simp only [charge,if_neg e,if_neg h,g.price_sum f,mul_sum,mul_assoc,
        add_mul,sum_add_distrib]

theorem linear (p : Plan) (f : ℕ → ℤ) :
    g.value p f = ∑ n ∈ range 484, g.value p (basis n) * f n :=
  have h (i j : Label) :
      (if i < j then g.charge p f i j else 0) =
      ∑ n ∈ range 484, (if i < j then g.charge p (basis n) i j else 0) * f n :=
    if e : i < j then by simpa only [if_pos e] using g.charge_sum p f i j
    else by simp [e]
  by simp only [value_eq,h,sum_mul]
     exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

theorem signed_bound (v n : ℕ) : |Factory.signed 128 v n| ≤ (2:ℤ)^128 :=
  have h : Nat.land (2^127-1) (CAP.slot 128 v n) < 2^128 :=
    lt_of_le_of_lt Nat.and_le_right (CAP.slot_lt _ _ _)
  have b : (↑(Nat.land (2^127-1) (CAP.slot 128 v n)) : ℤ) ≤ 2^128 := by exact_mod_cast h.le
  by simp only [Factory.signed,show 128-1=127 by rfl]; split <;> simp only [abs_neg,Int.abs_natCast] <;> exact b

theorem cost_bound (i j : Label) : |g.cost i j 3| ≤ (2:ℤ)^128 :=
  by rw [cost,if_pos (show 3 < 4 by decide)]; exact signed_bound _ _

theorem active_bound (n : ℕ) (i j : Label) : |g.price (basis n) i j| ≤ 1 :=
  by unfold price basis; split_ifs <;> norm_num

theorem piece_bound (n : ℕ) (i j : Label) (v : ℤ) (h : |v| ≤ 2^128) :
    |v * g.price (basis n) i j| ≤ (2:ℤ)^128 :=
  (abs_mul _ _).trans_le ((mul_le_mul h (g.active_bound n i j)
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _))

theorem charge_bound (p : Plan) (n : ℕ) (i j : Label) :
    |g.charge p (basis n) i j| ≤ (5:ℤ) * 2^128 :=
  have h (a b : Label) (k : ℕ) := g.piece_bound n a b (alpha (cell p i j) k) (signed_bound _ _)
  if e : edge g.q i j = true then by
    rw [charge,if_pos e]
    exact (g.piece_bound _ _ _ _ ((abs_neg _).trans_le (g.cost_bound i j))).trans (by decide)
  else if hz : cell p i j = 0 then by simp [charge,e,hz]
  else
    let u := fst (cell p i j)
    let v := snd (cell p i j)
    by simp only [charge,if_neg e,if_neg hz]
       apply abs_le.mpr
       have h₁ := abs_le.mp (h u i 0)
       have h₂ := abs_le.mp (h u j 1)
       have h₃ := abs_le.mp (h v i 2)
       have h₄ := abs_le.mp (h v j 3)
       have h₅ := abs_le.mp (h u v 4)
       change _ ≤ alpha (cell p i j) 0 * g.price (basis n) u i + _ + _ + _ + _ ∧ _
       dsimp only [u,v] at *
       omega

theorem bounded (p : Plan) (n : ℕ) : |g.value p (basis n)| < (2:ℤ)^144 :=
  have h : |g.value p (basis n)| ≤ ∑ _i : Label, ∑ _j : Label, (5:ℤ)*2^128 :=
    by rw [value_eq]
       refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
       refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
       split
       · exact g.charge_bound _ _ _ _
       · norm_num
  h.trans_lt (by norm_num [Label])

theorem cancel (p : Plan) (h : g.value p packed = 0) (f : ℕ → ℤ) : g.value p f = 0 :=
  have e : ∑ i ∈ range 484, g.value p (basis i) * 2^(144*i) ≡ 0 [ZMOD (2:ℤ)^(144*484)] :=
    by rw [show (∑ i ∈ range 484, g.value p (basis i) * 2^(144*i)) = 0 from
      (g.linear p packed).symm.trans h]
  have z := CAP.Wsos.digits_unique 144 484 _ (fun i _ => g.bounded p i) e
  (g.linear p f).trans (sum_eq_zero fun i hi => by rw [z i (mem_range.mp hi),zero_mul])

end T22.Labelled.Seal.Gates
