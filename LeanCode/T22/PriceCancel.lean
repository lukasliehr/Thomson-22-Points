import T22.RankStar
import T22.Rank

/-! A24. Independent local prices for the nonempty insertion branch.
Directed prices charge the two endpoints separately. A lost common neighbor
is counted once even when both of its spokes were inserted. -/
noncomputable section
namespace T22.Price
open scoped Classical
open Finset Rank Rank.Labels Rank.Star

structure Prices where
  arc : Pairs
  loss : Pairs
  A : ℝ
  B : ℝ
  C : ℝ

def touches (q : ℕ) (v : Label) (s : Finset Label) (i j : Label) : Prop :=
  edge q v i = true ∧ edge q v j = true ∧ (i ∈ s ∨ j ∈ s)

def lostSet (q : ℕ) (W : Marking) (i j : Label) : Finset Label :=
  univ.filter fun v => touches q v (W v) i j

def lost (q : ℕ) (W : Marking) (i j : Label) := (lostSet q W i j).card

theorem mem_lost {q : ℕ} {W : Marking} {i j v : Label} :
    v ∈ lostSet q W i j ↔ touches q v (W v) i j :=
  mem_filter.trans (and_iff_right (mem_univ _))

def directed (W : Marking) (p : Prices) (i j : Label) : ℝ :=
  if j ∈ W i then p.arc i j else 0

def due (q : ℕ) (p : Prices) (v : Label) (s : Finset Label) (i j : Label) : ℝ :=
  if touches q v s i j then p.loss i j else 0

def star (q : ℕ) (p : Prices) (v : Label) (s : Finset Label) : ℝ :=
  (∑ i ∈ s, p.arc v i) + pairs (due q p v s) + p.A * extreme q v s + (p.C-p.B)*s.card

def rebate (q : ℕ) (W : Marking) (p : Prices) (i j : Label) : ℝ :=
  directed W p i j + directed W p j i + lost q W i j * p.loss i j

def bonus (p : Prices) := -5*p.A+2*p.B-12*p.C

theorem pair_sum (f : Label → Pairs) :
    ∑ v, pairs (f v) = pairs (fun i j => ∑ v, f v i j) :=
  calc
    _ = ∑ i, ∑ v, ∑ j, if i < j then f v i j else 0 := sum_comm
    _ = _ := sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ =>
      if h : i < j then by simp [h] else by simp [h])

theorem lost_sum (q : ℕ) (W : Marking) (p : Prices) (i j : Label) :
    ∑ v, due q p v (W v) i j = (lost q W i j : ℝ) * p.loss i j :=
  calc
    _ = ∑ _v ∈ lostSet q W i j, p.loss i j := (sum_filter (fun v => touches q v (W v) i j) (fun _ => p.loss i j)).symm
    _ = _ := by simp only [sum_const,nsmul_eq_mul,lost]

theorem arc_sum {q : ℕ} {W : Marking} (hw : ∀ i, allowed q i (W i)) (p : Prices) (i : Label) :
    ∑ j ∈ univ.erase i, directed W p i j = ∑ j ∈ W i, p.arc i j :=
  have hi : i ∉ W i := fun h =>
    Bool.false_ne_true ((edge_diag q i).symm.trans (mem_filter.mp ((hw i).1 h)).2)
  have e : (univ.erase i).filter (fun j => j ∈ W i) = W i :=
    Finset.ext fun j => ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => hi (eq ▸ h), mem_univ j⟩, h⟩⟩
  (sum_filter (fun j => j ∈ W i) (p.arc i)).symm.trans (sum_congr e fun _ _ => rfl)


structure Admissible (q : ℕ) (W : Marking) : Prop where
  localChoice : ∀ i, allowed q i (W i)
  least : 2 ≤ ∑ i, (W i).card
  most : ∑ i, (W i).card ≤ 12
  extremeBound : ∑ i, extreme q i (W i) ≤ 5

structure Positive (p : Prices) : Prop where
  a : 0 ≤ p.A
  b : 0 ≤ p.B
  c : 0 ≤ p.C

variable {q : ℕ} {W : Marking} {p : Prices}

theorem rebate_sum (q : ℕ) (W : Marking) (p : Prices) :
    pairs (rebate q W p) =
     pairs (fun i j => directed W p i j + directed W p j i) +
     pairs (fun i j => (lost q W i j : ℝ) * p.loss i j) := pairs_add _ _

theorem cancellation (p : Prices) (hw : Admissible q W) :
    ∑ v, star q p v (W v) = pairs (rebate q W p) +
      p.A * (∑ v, (extreme q v (W v) : ℝ)) + (p.C-p.B) * ∑ v, ((W v).card : ℝ) := by
  simp only [star, sum_add_distrib, ← mul_sum, pair_sum (fun v => due q p v (W v)),
    lost_sum, rebate_sum,
    directed_sum (directed W p), arc_sum hw.localChoice]

theorem slack (hp : Positive p) (hw : Admissible q W) :
    (∑ v, star q p v (W v)) + bonus p ≤ pairs (rebate q W p) :=
  have ev : (∑ i, (extreme q i (W i) : ℝ)) ≤ 5 := by exact_mod_cast hw.extremeBound
  have w1 : 2 ≤ (∑ i, ((W i).card : ℝ)) := by exact_mod_cast hw.least
  have w2 : (∑ i, ((W i).card : ℝ)) ≤ 12 := by exact_mod_cast hw.most
  by
    linarith only [cancellation p hw, show bonus p = -5*p.A+2*p.B-12*p.C from rfl,
      mul_le_mul_of_nonneg_left ev hp.a, mul_le_mul_of_nonneg_left w1 hp.b,
      mul_le_mul_of_nonneg_left w2 hp.c]


structure Sheet where
  F : Factors 7
  prices : Prices
  pairLo : Pairs
  starLo : Label → ℝ

def Sheet.total (s : Sheet) : ℝ :=
  pairs s.pairLo + (∑ i, s.starLo i) + bonus s.prices - (traceZ s.F : ℝ)/2^30

structure StarCheck (q : ℕ) (s : Sheet) : Prop where
  positive : Positive s.prices
  lower : ∀ i (W : Finset Label), allowed q i W → s.starLo i ≤ star q s.prices i W

def PairCheck (q : ℕ) (W : Marking) (Y : Config) (s : Sheet) : Prop :=
  ∀ i j, i < j →
    s.pairLo i j + rebate q W s.prices i j ≤ ‖Y i - Y j‖⁻¹ - 2 * charge s.F Y i j / 2^30

theorem screen {s : Sheet} {Y : Config} {U : ℝ} (hw : Admissible q W)
    (hs : StarCheck q s) (ht : U < s.total) (hp : PairCheck q W Y s) : Screen Y U :=
  have lower : (∑ i, s.starLo i) + bonus s.prices ≤ pairs (rebate q W s.prices) :=
    (add_le_add_left (sum_le_sum (s := univ) (fun i _ => hs.lower i (W i) (hw.localChoice i)))
      _).trans (slack hs.positive hw)
  .zonal s.F (by decide) (fun i j => s.pairLo i j + rebate q W s.prices i j) hp
    (show _ < pairs (fun i j => s.pairLo i j + rebate q W s.prices i j) from
      lt_of_lt_of_eq (b := pairs s.pairLo + pairs (rebate q W s.prices))
        (by linarith only [lower, show U < pairs s.pairLo + (∑ i, s.starLo i) +
          bonus s.prices - (traceZ s.F : ℝ)/2^30 from ht]) (pairs_add _ _).symm)

end T22.Price
