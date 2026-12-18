import T22.PriceStripe

noncomputable section
namespace T22.Price.Stripe
open CAP CAP.Enum Finset Rank Rank.Labels Replay

variable {d i j : ℕ}

def mixed (t i j : ℕ) := ((t.testBit i) && (t.testBit j)).toNat
def either (t i j : ℕ) := ((t.testBit i) || (t.testBit j)).toNat
def bothWord (d i j : ℕ) := Nat.land (flags d i) (flags d j)
def eitherWord (d i j : ℕ) := Nat.sub (Nat.add (flags d i) (flags d j)) (bothWord d i j)

theorem bad_eq (hd : d ≤ 10) :
    packSum 52 (2^d) (notAllowed d) = bad d :=
  agrees_eq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    ((allBelow_iff _ _).mp accurate d (Nat.lt_succ_of_le hd))).1).1

theorem ext_eq (hd : d ≤ 10) :
    packSum 52 (2^d) (special d) = ext d :=
  agrees_eq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    ((allBelow_iff _ _).mp accurate d (Nat.lt_succ_of_le hd))).1).2

theorem flag_eq (hd : d ≤ 10) (hi : i < d) :
    packSum 52 (2^d) (fun t => bit t i) = flags d i :=
  agrees_eq ((allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp
    ((allBelow_iff _ _).mp accurate d (Nat.lt_succ_of_le hd))).2 i hi)

theorem bit_lt (i t : ℕ) : bit t i < 2^52 := by unfold bit; cases t.testBit i <;> decide

theorem mixed_eq (hd : d ≤ 10) (hi : i < d) (hj : j < d) :
    packSum 52 (2^d) (fun t => mixed t i j) = bothWord d i j :=
  have he (t : ℕ) : mixed t i j = (bit t i &&& bit t j) :=
    by unfold mixed bit; cases t.testBit i <;> cases t.testBit j <;> decide
  by simp only [he,← packSum_and 52 (2^d) (fun t => bit t i) (fun t => bit t j)
    (fun t _ => bit_lt i t) (fun t _ => bit_lt j t), flag_eq hd hi,flag_eq hd hj,bothWord]; rfl

theorem either_eq (hd : d ≤ 10) (hi : i < d) (hj : j < d) :
    packSum 52 (2^d) (fun t => either t i j) = eitherWord d i j :=
  have he (t : ℕ) : either t i j = bit t i + bit t j - mixed t i j :=
    by unfold either bit mixed; cases t.testBit i <;> cases t.testBit j <;> decide
  have hn (t : ℕ) : mixed t i j ≤ bit t i + bit t j :=
    by unfold bit mixed; cases t.testBit i <;> cases t.testBit j <;> decide
  by simp only [he,← packSum_sub 52 (2^d) (fun t => bit t i + bit t j) (fun t => mixed t i j)
    (fun t _ => hn t),packSum_add,flag_eq hd hi,flag_eq hd hj,mixed_eq hd hi hj,eitherWord]; rfl

end T22.Price.Stripe
