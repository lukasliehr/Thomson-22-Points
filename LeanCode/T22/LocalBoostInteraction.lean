import T22.LocalBoostBlocks

/-! Sum the diagonal and off-diagonal blocks in the certificate. -/
namespace T22.Boost
open scoped RealInnerProductSpace
open Finset Matrix
noncomputable section
variable (b : Bool)

private def radialCost (X d : Config) (i t : Label) : ℝ :=
  if i = t then 0 else
    beta b X i t * ⟪X t,d i⟫^2 - ⟪X i,X t⟫ * half X i t * ‖d i‖^2

private def offCost (X d : Config) (i j : Label) : ℝ :=
  if i = j then 0 else
    beta b X i j * ⟪X j,d i⟫ * ⟪X i,d j⟫ + half X i j * ⟪d i,d j⟫

private theorem radial_block (X d : Config) (i t : Label) :
    blockForm (fun k l => radialPair b X i k l t) (d i) (d i) = radialCost b X d i t :=
  if h : i = t then by simp [radialPair, radialCost, h, blockForm]
  else by
    simp only [radialPair, radialCost, if_neg h, block_sub, block_diag, block_outer,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc]

private theorem diagonal_block (X d : Config) (i : Label) :
    blockForm (fun k l => interaction b X i k i l) (d i) (d i) =
      360 * ⟪X i,d i⟫^2 + ∑ t, radialCost b X d i t := by
  simp only [interaction, if_true, block_add, block_outer, block_sum, radial_block,
    sq, ← mul_assoc]

private theorem off_block (X d : Config) {i j : Label} (h : i ≠ j) :
    blockForm (fun k l => interaction b X i k j l) (d i) (d j) = offCost b X d i j := by
  simp only [interaction, offCost, if_neg h, block_add, block_outer, block_diag]

private theorem interaction_row (X d : Config) (i : Label) :
    (∑ j, blockForm (fun k l => interaction b X i k j l) (d i) (d j)) =
    360 * ⟪X i,d i⟫^2 + ∑ j, (radialCost b X d i j + offCost b X d i j) :=
  let D := 360 * ⟪X i,d i⟫^2 + ∑ t, radialCost b X d i t
  calc
    _ = ∑ j, ((if i = j then D else 0) + offCost b X d i j) :=
      sum_congr rfl fun j _ =>
        if h : i = j then by simpa [h, D, offCost] using diagonal_block b X d j
        else by simpa only [if_neg h, zero_add] using off_block b X d h
    _ = _ := by simp [sum_add_distrib, D, add_assoc]

private theorem sum_unordered (f : Label → Label → ℝ) (h : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = ∑ i, ∑ j, if i < j then f i j + f j i else 0 :=
  let a := fun i j => if i < j then f i j else 0
  let b := fun i j => if i < j then f j i else 0
  let e : ∀ i j, f i j = a i j + b j i := fun i j =>
    (lt_trichotomy i j).elim (fun h => by simp [a, b, h, h.not_gt])
      (fun h' => h'.elim (fun e => by simp [a,b,e,h])
        (fun h => by simp [a,b,h,h.not_gt]))
  calc
    _ = ∑ i, ∑ j, (a i j + b j i) := sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
    _ = (∑ i, ∑ j, a i j) + ∑ i, ∑ j, b j i := by simp only [sum_add_distrib]
    _ = (∑ i, ∑ j, a i j) + ∑ j, ∑ i, b j i := congrArg ((∑ i, ∑ j, a i j) + ·) sum_comm
    _ = ∑ i, ∑ j, (a i j + b i j) := by simp only [sum_add_distrib]
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      if h : i < j then by simp [a,b,h] else by simp [a,b,h]

def costPair (X d : Config) (i j : Label) : ℝ :=
  (⟪d i, d j⟫ - ⟪X i, X j⟫/2 * (‖d i‖^2 + ‖d j‖^2)) / ‖X i - X j‖^3 +
    beta b X i j * (⟪X i, d j⟫ + ⟪X j, d i⟫)^2

private theorem cost_combined (X d : Config) {i j : Label} (h : i < j) :
    radialCost b X d i j + offCost b X d i j + (radialCost b X d j i + offCost b X d j i)
      = costPair b X d i j := by
  simp only [radialCost, offCost, if_neg h.ne, if_neg h.ne', costPair, beta_swap b X i j, half,
    norm_sub_rev (X j) (X i), real_inner_comm (X i) (X j), real_inner_comm (d i) (d j),
    _root_.mul_inv_rev]
  ring

theorem interaction_form (X d : Config) :
    (∑ i, ∑ j, blockForm (fun k l => interaction b X i k j l) (d i) (d j)) =
      (∑ i, ∑ j, if i < j then costPair b X d i j else 0) + 360 * ∑ i, ⟪X i,d i⟫^2 :=
  let f := fun i j => radialCost b X d i j + offCost b X d i j
  let h : ∀ i, f i i = 0 := fun i => by simp [f, radialCost, offCost]
  calc
    _ = ∑ i, (360 * ⟪X i,d i⟫^2 + ∑ j, f i j) := sum_congr rfl fun i _ => interaction_row b X d i
    _ = (∑ i, ∑ j, f i j) + 360 * ∑ i, ⟪X i,d i⟫^2 := by rw [sum_add_distrib, add_comm, mul_sum]
    _ = _ := congrArg (· + 360 * ∑ i, ⟪X i,d i⟫^2) <|
      (sum_unordered f h).trans <| sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
        if hij : i < j then by simp only [if_pos hij, f, cost_combined b X d hij]
        else by simp only [if_neg hij]
end
end T22.Boost


