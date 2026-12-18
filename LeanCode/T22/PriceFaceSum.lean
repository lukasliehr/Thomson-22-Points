import T22.PricePlan

/-! Allocate each directed correction once, each loss once per affected
face, and cancel opposite price transfers. The edge and nonedge bounds
are kept separate until all the triangle inequalities have been summed. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open Rank (pairs charge Pairs Label)
open scoped RealInnerProductSpace Classical

def chargeAt (p : Plan) (i j : Label) (t : ℝ) :=
  (minus t)⁻¹ - 2 * kernel p.sheet i j t / 2^30

def residual (p : Plan) (q : ℕ) (Y : Config) (i j : Label) :=
  chargeAt p i j ⟪Y i,Y j⟫ - rebate q (actual Y q) p.sheet.prices i j - p.sheet.pairLo i j

def beforeLoss (p : Plan) (q : ℕ) (Y : Config) (i j : Label) :=
  chargeAt p i j ⟪Y i,Y j⟫ -
    (directed (actual Y q) p.sheet.prices i j + directed (actual Y q) p.sheet.prices j i) -
    p.sheet.pairLo i j

def raw (p : Plan) (q : ℕ) (Y : Config) (i j k : Label) :=
  if face q i j k then
    beforeLoss p q Y i j - 2 * due q p.sheet.prices k (actual Y q k) i j +
    p.term q Y i j k +
    sign q i j k * p.transfer i j ⟪Y i,Y j⟫ (decide (j ∈ actual Y q i)) -
    (if j ∈ actual Y q i then p.β i j else 0) * excess (Y i) (Y j) (Y k)
  else 0

def edgeCost (p : Plan) (q : ℕ) (Y : Config) (i j : Label) :=
  if edge q i j then residual p q Y i j else 0

def restCost (p : Plan) (q : ℕ) (Y : Config) (i j : Label) :=
  if edge q i j then 0 else residual p q Y i j

variable {Y : Config} {q : ℕ} {p : Plan} {i j k : Label}

theorem due_filter (e : edge q i j = true) (x : Prices) (w : Rank.Star.Marking) :
    (if face q i j k then due q x k (w k) i j else 0) = due q x k (w k) i j :=
  if h : touches q k (w k) i j then
    have hf : face q i j k = true :=
      Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨e,(Rank.edge_swap _ _ _).trans h.1⟩,
          (Rank.edge_swap _ _ _).trans h.2.1⟩
    if_pos hf
  else by simp [due,h]

theorem nonnegative (s : Census.State Y q) (f : Fan Y q) (h : Correct q p) (i j : Label) :
    0 ≤ (if j ∈ actual Y q i then p.β i j else 0) *
      ∑ k, if face q i j k then excess (Y i) (Y j) (Y k) else 0 :=
  if hw : j ∈ actual Y q i then
    mul_nonneg ((if_pos hw : (if j ∈ actual Y q i then p.β i j else 0) = _).symm ▸ h.nonneg i j)
      (delaunay s f (inserted.mp hw).1 (inserted.mp hw).2)
  else by simp [hw]

theorem raw_sum (s : Census.State Y q) (f : Fan Y q) (h : Correct q p) (i j : Label) :
    ∑ k, raw p q Y i j k ≤ 2 * edgeCost p q Y i j + ∑ k, p.term q Y i j k :=
  if e : edge q i j = true then
    have ht : ∀ k, (if face q i j k then p.term q Y i j k else 0) = p.term q Y i j k :=
      fun k => by cases hk : face q i j k <;> simp [Plan.term,hk]
    have hc : (∑ k, if face q i j k then beforeLoss p q Y i j else 0) = 2*beforeLoss p q Y i j :=
      by rw [← sum_filter,sum_const,common_faces s.toValidCounts _ _ e]; simp
    have hd (k : Label) :
        raw p q Y i j k =
        (if face q i j k then beforeLoss p q Y i j else 0) -
          2 * due q p.sheet.prices k (actual Y q k) i j + p.term q Y i j k +
        (if face q i j k then sign q i j k else 0) *
          p.transfer i j ⟪Y i,Y j⟫ (decide (j ∈ actual Y q i)) -
        (if j ∈ actual Y q i then p.β i j else 0) *
          (if face q i j k then excess (Y i) (Y j) (Y k) else 0) :=
      have a := due_filter (k:=k) e p.sheet.prices (actual Y q)
      have b := ht k
      by cases hk : face q i j k <;> simp [raw,hk] at a b ⊢; simp [← a,← b]
    by
      simp only [hd,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,hc,
        cancel_sign,zero_mul,add_zero,lost_sum,edgeCost,e,if_true]
      exact (sub_le_self _ (nonnegative s f h i j)).trans_eq
        (by unfold beforeLoss residual rebate; ring)
  else by simp [raw,face,edgeCost,e,Plan.term]


def directed (p : Plan) (q : ℕ) (Y : Config) (i j k : Label) : ℝ :=
  if i<j then raw p q Y i j k else 0

def anglePrice (p : Plan) (q : ℕ) (Y : Config) (i j k : Label) :=
  p.α k * (if face q i j k then corner Y i j k else 0)

def fee (p : Plan) (q : ℕ) (Y : Config) (i j k : Label) :=
  directed p q Y i j k + directed p q Y j i k + anglePrice p q Y i j k

theorem angle_sum (s : Census.State Y q) (f : Fan Y q) (p : Plan) :
    Strong.total (anglePrice p q Y) = 4 * π * ∑ k, p.α k :=
  calc
    _ = ∑ k, ∑ i, ∑ j, anglePrice p q Y i j k := Rank.rotate_sum _
    _ = ∑ k, 4 * π * p.α k :=
      sum_congr rfl fun k _ =>
        by simp only [anglePrice, ← Finset.sum_mul,Fan.angle_sum s f k,mul_comm (p.α k)]
    _ = _ := (mul_sum _ _ _).symm

theorem fee_sum (s : Census.State Y q) (f : Fan Y q) (p : Plan) :
    Strong.total (fee p q Y) =
      2 * pairs (fun i j => ∑ k, raw p q Y i j k) + 4*π * ∑ k, p.α k :=
  have rev : Strong.total (fun i j k => directed p q Y j i k) = Strong.total (directed p q Y) :=
    sum_comm
  have he : Strong.total (directed p q Y) = pairs (fun i j => ∑ k, raw p q Y i j k) :=
    by simp only [Strong.total,directed,pairs,← ite_sum_zero]
  have ha := angle_sum s f p
  by simp only [Strong.total] at rev he ha; simp only [Strong.total,fee,sum_add_distrib,
    rev,he,ha,two_mul]

end T22.Price.Chart
