import T22.PriceSpeed

/-! The all-integer budget read directly from the packed pair and star
floors. Every diagonal of all seven Gram factors is subtracted. -/
noncomputable section
namespace T22.Price.Speed
open CAP CAP.Enum Finset Rank Rank.Labels Replay
open T22.Packed.Fast (addUp addUp_eq diag)

def pairWord (p : Payload) (i j : ℕ) :=
  Bool.rec (motive := fun _ => ℕ) 9223372036854775808
    (slot 64 p.pairs (Nat.add (Nat.mul 22 i) j)) (Nat.blt i j)

def total (p : Payload) :=
  let w := addUp 22 fun i => addUp 22 (pairWord p i)
  let h := addUp 22 (slot 40 p.stars)
  Nat.blt (Nat.add (Nat.mul 18528753615 (2^56))
    (Nat.mul 100000000 (Nat.add (Nat.mul 484 (2^63))
      (Nat.mul (2^26) (22*2^39 + 5*p.A + 12*p.C + Lanes.add (fun k => diag (matrix p k)))))))
    (Nat.mul 100000000 (Nat.add w
      (Nat.mul (2^26) (h + 2*p.B + 7*22*34359738368))))

theorem pair_price (p : Payload) (i j : Label) :
    (pairWord p i j : ℤ) = (if i < j then (record p).minPair i j else 0) + 2^63 :=
  if h : i < j then by simp only [pairWord,Nat.blt_eq.mpr h,if_pos h,record,sub_add_cancel,ij]
  else by
    have he := Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp (show ¬ i.val < j.val from h))
    simp only [pairWord, he, if_neg h, zero_add]
    decide +kernel

theorem pair_value (p : Payload) :
    ((addUp 22 fun i => addUp 22 (pairWord p i) : ℕ):ℤ) =
      ((pairs (record p).minPair : ℤ) + 484*2^63) := by
  simp only [addUp_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, pair_price,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,pairs]
  ring

theorem stars_value (p : Payload) :
    ((addUp 22 (slot 40 p.stars):ℕ):ℤ) = (∑ i, (record p).minStar i) + 22*2^39 := by
  simp only [addUp_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, record, sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem total_ok {p : Payload} (h : total p = true) : checkTotal p = true :=
  have e := (Int.ofNat_lt.mpr (Nat.blt_eq.mp h))
  by
    simp only [Nat.mul_eq,Nat.add_eq] at e
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pair_value,stars_value] at e
    have hd := diagonal_eq p
    simp only [diagonal] at hd
    simp only [checkTotal,amount_eq,Record.total,decide_eq_true_eq]
    simp only [Lanes.add_spec,Nat.cast_sum] at e hd
    rw [show (record p).A = (p.A:ℤ) from rfl,show (record p).B = (p.B:ℤ) from rfl,
      show (record p).C = (p.C:ℤ) from rfl]
    linarith only [e,hd]

end T22.Price.Speed

