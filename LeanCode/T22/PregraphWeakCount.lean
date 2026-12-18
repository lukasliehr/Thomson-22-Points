import T22.PregraphResum

/-! Counting inserted edges by their adjacent faces. The two incident
triangles each yield one copy of the signed allowance. -/
noncomputable section
namespace T22.Pregraph
open Finset Rank Rank.Labels Rank.TripleSum Strong

def weak (Y : Frame) (i j : I) : ℕ := if j ∈ Price.actual Y Y.q i then 1 else 0
def losses (Y : Frame) := ∑ i, (Price.actual Y Y.q i).card
def weakCount (Y : Frame) := pairs (weak Y)

variable (Y : Frame)

theorem weak_sym (i j) : weak Y i j = weak Y j i :=
  if_congr Price.reverse rfl rfl

theorem weak_diag (i) : weak Y i i = 0 :=
  if_neg fun h => Price.different (Price.inserted.mp h).1 rfl

theorem weak_row (i) : (∑ j, weak Y i j) = (Price.actual Y Y.q i).card := by
  simp [weak]

theorem even_losses : losses Y = 2*weakCount Y :=
  let f := fun i j : I => (weak Y i j : ℝ)
  have eq := Rank.split_sum f (fun i j => congrArg Nat.cast (weak_sym Y i j))
  by simp only [f,weak_diag,Nat.cast_zero,sum_const_zero,zero_add,pairs] at eq
     exact Nat.cast_injective (R:=ℝ) (by simpa only [losses,weakCount,pairs,← weak_row,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using eq)

def toll (k : ℕ) (x y w : Side) : ℝ :=
  if x.e && y.e && w.e then if x.t < 0.475 then scale k else 0 else 0

def total (k : ℕ) (x y w : Side) :=
  toll k x y w + toll k y x w + toll k w x y

def cornerFee (k : ℕ) (Y : Frame) (i j m : I) :=
  toll k (tag Y i j) (tag Y i m) (tag Y j m)

theorem toll_swap (k : ℕ) (x y w : Side) : toll k x y w = toll k x w y :=
  by simp only [toll,Bool.and_assoc,Bool.and_comm y.e w.e]

theorem total12 (k : ℕ) (x y w : Side) : total k x y w = total k y x w :=
  by simp only [total,toll_swap k w x y,add_comm (toll k x y w) (toll k y x w)]

theorem total23 (k : ℕ) (x y w : Side) : total k x y w = total k x w y :=
  by simp only [total,toll_swap k x y w,add_right_comm (toll k x w y) (toll k y x w)]


theorem fee_at (k : ℕ) (i j m : I) :
    (if i ≠ m ∧ j ≠ m then cornerFee k Y i j m else 0) =
      (if face Y.q i j m then (weak Y i j:ℝ) * scale k else 0) :=
  if h : face Y.q i j m then
    have e := Bool.and_eq_true_iff.mp h
    have d := Bool.and_eq_true_iff.mp e.1
    have z : i ≠ m ∧ j ≠ m := ⟨Price.different d.2,Price.different e.2⟩
    by simp [z.1,z.2,cornerFee,toll,tag,flag,weak,Price.inserted,d.1,d.2,e.2,face,TripleSum.gram]
  else
    by simp [cornerFee,toll,tag,flag,show (edge Y.q i j && edge Y.q i m && edge Y.q j m) = false from Bool.eq_false_iff.mpr h,h]


theorem fee_sum_pair (k : ℕ) (i j : I) :
    shareSum (cornerFee k Y) i j = (weak Y i j:ℝ) * (2*scale k) :=
  if h : edge Y.q i j then
    by simp only [shareSum,fee_at,← sum_filter,sum_const,common_faces Y.state.toValidCounts i j h,
      nsmul_eq_mul,Nat.cast_ofNat]; ring
  else
    have z : weak Y i j = 0 := if_neg fun m => h (Price.inserted.mp m).1
    by simp [shareSum,fee_at,face,h,z]

theorem fee_sum (k : ℕ) :
    triples (shares (cornerFee k Y)) = (losses Y:ℝ) * scale k :=
  have he : pairs (fun i j => (weak Y i j:ℝ)) = ↑(weakCount Y) :=
    by simp only [weakCount,pairs,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  have eq : shareSum (cornerFee k Y) = fun i j => 2*scale k * (weak Y i j:ℝ) :=
    funext fun i => funext fun j => (fee_sum_pair Y k i j).trans (mul_comm _ _)
  by rw [← share_identity,eq,pairs_scale,he,even_losses,Nat.cast_mul,Nat.cast_ofNat]; ring

end T22.Pregraph
