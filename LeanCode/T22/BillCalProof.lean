import T22.BillCal
import T22.RankCalAll

/-! Cancel the bias shared by all seven terms of the calibrated table.
The extra coefficient and both overflow tests are retained. -/
noncomputable section
namespace T22.Price.Cal.Light
open CAP CAP.Enum Rank Rank.Labels Replay Finset
open Batch (mag column high bias)
open Simple (neg width biasSum short correct_aux slot40 sevenForce)
open Lanes (Order Box)
theorem limit {b : Box} {a : ℕ} (h : Cal.Good b a) (i : Order) :
    b.p i ≤ 536870911 * ones 64 640 :=
  let ⟨hc,hd⟩ := Cal.fits_spec _ (h.coeff i)
  calc
    _ = packSum 64 640 (slot 64 (b.p i)) := hc.symm
    _ ≤ packSum 64 640 (fun _ => 536870911) :=
      sum_le_sum fun j hj => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hd j (mem_range.mp hj)))
    _ = _ := by rw [packSum_const,ones_eq _ _ (by decide)]

theorem price_eq (z : Batch.Weights) (b : Box) {a : ℕ} (h : Cal.Good b a) (k : ℕ) :
    price7 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) b k = Nat.add (Nat.mul k (ones 64 640))
    (Nat.add (Nat.mul 1073741824 b.q) (Lanes.add fun i => Nat.mul (mag (z i)) (column (z i) (b.p i)))) := by
  have c (i : Order) :
      z i * b.p i + neg (z i)*(536870911 * ones 64 640) =
      mag (z i) * column (z i) (b.p i) + 34359738368 * b.p i := by
    simp only [column,Nat.blt_eq,mag,bias,neg,Nat.sub_eq,Nat.add_eq,Nat.mul_eq]
    exact correct_aux _ _ _ _ (limit h i)
  have e := Finset.sum_congr (s₁ := (Finset.univ : Finset Order)) rfl fun i _ => c i
  simp only [sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at e
  unfold price7 biasSum
  rw [short (fun i => neg (z i)), short b.p,short (fun i => Nat.mul (z i) (b.p i))]
  have shift (x i : ℕ) : Nat.shiftLeft x i = x * 2^i := Nat.shiftLeft_eq x i
  simp only [Lanes.add_spec,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,shift]
  apply Nat.sub_eq_of_eq_add
  rw [show (2:ℕ)^35 = 34359738368 by decide, show (2:ℕ)^30 = 1073741824 by decide]
  calc
    _ = k*ones 64 640 + b.q*1073741824 +
        ((∑ i, z i*b.p i) + (∑ i, neg (z i)) * (536870911*ones 64 640)) := by ring
    _ = _ := by rw [e]; ring


theorem accept_eq (z : Batch.Weights) (b : Box) (a : ℕ) (h : Cal.Good b a) (P N : ℕ) :
    accept (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (Batch.size z) b a P N =
      Batch.accepts z b a P N := by
  have force {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  have shift (x i : ℕ) : Nat.shiftLeft x i = x * 2^i := Nat.shiftLeft_eq x i
  simp only [accept,Batch.accepts,force,shift,price_eq z b h,Batch.cost]
  rfl

theorem atKey_eq (p : Payload) (i j : Label) (M : Batch.Weights) (k : ℕ) :
    let z := fun a => slot40 (M a) i j
    atKey p i j (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (Batch.size z) k =
      Batch.stage p M i j k := by
  let z := fun a => slot40 (M a) i j
  have force {α : Type} (x : ℕ) (F : ℕ → α) : frcN x F = F x := rfl
  funext t
  have he : (fun a => slot 40 (M a) (i.val+23*j.val)) = z := rfl
  simp only [atKey,Batch.stage,force]
  by_cases h : present k t.index = true
  · rw [he,accept_eq z _ _ (Cal.bank.widths h)]
  · rw [Bool.eq_false_iff.mpr h]
    simp

theorem chord_eq {q : ℕ} (hg : q < 2^234) (i j : Label) : chord q i j = kind q i j := by
  simp only [chord,Speed.degree_eq hg,shared,near,Direct.Wide.neigh_eq hg,
    Direct.Fast.common_eq',kind]

theorem compare_eq {q : ℕ} (hg : q < 2^234) (i j : Label) (f : TypeKey → Bool) :
    Simple.compareWith q i j f = Batch.core q i j f := by
  simp only [Simple.compareWith,Quick.neighbors,Direct.Wide.neigh_eq hg,Direct.Fast.common_eq',
    Direct.Fast.deg_eq,Batch.core]

end T22.Price.Cal.Light
