import T22.FaceMarkedRates

/-! Recover the count and valence constraints with a factor for each
incidence of a missing contact in the mesh. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

open Rank.Labels Moment.Marked Endgame
namespace Piece.Rates

variable (r : Rates) {Y : Config} {q w : ℕ} {m : Mesh} {c : Condition}

def cap (i : Label) := CAP.slot 128 r.atVertex i.val

def price (m : Mesh) (c : Condition) (i j : Label) : ℤ :=
  (r.first:ℤ) - r.last - r.cap i - r.cap j +
    r.forced * amount m c.inserted i j + r.demand * amount m c.group i j

def base (q : ℕ) (c : Condition) : ℤ :=
  (r.first:ℤ) - 6*r.last - (Labelled.sum22 fun i =>
    CAP.slot 128 r.atVertex i * (Rank.degree q (vertex i)-4)) +
    r.forced*c.inserted.length + r.demand*c.minimum

def localFee (Y : Config) (q : ℕ) (i j : Label) : ℝ :=
  if j ∈ Price.actual Y q i then (r.first:ℝ) - r.last - r.cap i - r.cap j else 0

theorem charge_floor (s : Setup Y q w) :
    (r.first:ℝ) - 6*r.last - (∑ i, (r.cap i:ℝ) * (Rank.degree q i-4:ℕ))
      ≤ Rank.pairs (r.localFee Y q) := by
  let b : Label → Label → ℝ := fun i j =>
    if j ∈ Price.actual Y q i then ((r.first:ℝ)-r.last)/2 - (r.cap i:ℝ) else 0
  have d (i) : r.localFee Y q i i = 0 := by
    have t : i ∉ Price.actual Y q i := fun g => Price.different (Price.inserted.mp g).1 rfl
    simp [localFee,t]
  have sym (i j) : r.localFee Y q i j = r.localFee Y q j i := by
    rw [localFee,localFee]
    simp only [Price.reverse (Y:=Y) (q:=q) (i:=i) (j:=j),sub_right_comm (_ - _) (r.cap i:ℝ)]
  have eq (i j) : r.localFee Y q i j = b i j + b j i := by
    simp only [localFee,b,Price.reverse (Y:=Y) (q:=q) (i:=i) (j:=j)]
    split <;> ring
  have eb (i : Label) : ∑ j, b i j =
      ((r.first:ℝ)-r.last)/2 * (Price.actual Y q i).card -
        (r.cap i:ℝ) * (Price.actual Y q i).card := by
    simp [b,mul_comm]
  have e := Rank.split_sum _ sym
  have u : (∑ i, ∑ j, b j i) = ∑ i, ∑ j, b i j := sum_comm
  simp only [d,sum_const_zero,zero_add] at e
  simp only [eq,sum_add_distrib,u,eb,sum_sub_distrib,← mul_sum] at e
  have lo : (2:ℝ) ≤ ∑ i, ((Price.actual Y q i).card:ℝ) :=
    by exact_mod_cast s.total_lower
  have hi : (∑ i, ((Price.actual Y q i).card:ℝ)) ≤ 12 :=
    by exact_mod_cast s.total_upper
  have bound : ∑ i, (r.cap i:ℝ) * (Price.actual Y q i).card ≤
      ∑ i, (r.cap i:ℝ) * (Rank.degree q i-4:ℕ) := sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_sub_of_add_le (s.separate i))) (Nat.cast_nonneg _)
  linarith only [e,bound,mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg r.first : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg r.last : (0:ℝ) ≤ _)]

def fee (m : Mesh) (c : Condition) (Y : Config) (q : ℕ) (i j : Label) : ℝ :=
  if j ∈ Price.actual Y q i then (r.price m c i j:ℝ)/2^96 else 0

theorem total (s : Setup Y q w) (hc : Holds (marking m Y) c) (hr : r.valid q m c) :
    (r.base q c:ℝ)/2^96 ≤ Rank.pairs (r.fee m c Y q) := by
  have z (i : Label) : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have forced := shadow Y q m c.inserted r.forced hr.1 (List.countP_eq_length.mpr hc.1).ge
  have demand := shadow Y q m c.group r.demand hr.2 hc.2.2
  have eq (i j : Label) : r.fee m c Y q i j =
      (r.localFee Y q i j + r.forced * charge Y q m c.inserted i j +
        r.demand * charge Y q m c.group i j)/2^96 := by
    simp only [fee,localFee,price,charge,Int.cast_sub,Int.cast_add,Int.cast_mul,
      Int.cast_natCast]
    split <;> simp
  have e : Rank.pairs (r.fee m c Y q) =
      (Rank.pairs (r.localFee Y q) +
       Rank.pairs (fun i j => r.forced * charge Y q m c.inserted i j) +
       Rank.pairs (fun i j => r.demand * charge Y q m c.group i j))/2^96 := by
    simp only [Rank.pairs,eq,sum_div,ite_div,← sum_add_distrib,ite_add_ite,add_zero,zero_div]
  rw [e]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simp only [base,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    sum22_cast,Nat.cast_mul,z]
  exact add_le_add (add_le_add (r.charge_floor s) forced) demand

end Piece.Rates
end T22.Labelled.Seal.Marked
