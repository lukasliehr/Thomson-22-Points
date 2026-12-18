import T22.PriceFaceSum

/-! C15 chart bounds. Numerical work is confined to the ordered stars,
one-dimensional nonedges and three-product triangles. The directed
price calculation is summed only at the actual consistent marking. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open Rank (pairs charge Pairs Label)
open scoped RealInnerProductSpace Classical

def Plan.budget (p : Plan) := p.sheet.total - π * ∑ k, p.α k

def TriangleLower (p : Plan) (q : ℕ) (Y : Config) :=
  ∀ i j k, face q i j k = true →
    0 ≤ fee p q Y i j k + fee p q Y j k i + fee p q Y k i j

def SingleLower (p : Plan) (q : ℕ) (Y : Config) :=
  ∀ i j, i < j → edge q i j = false →
    p.subsidy q i j ⟪Y i,Y j⟫ ≤ 2 * residual p q Y i j

variable {Y : Config} {q : ℕ} {p : Plan}

theorem triangle_sum (h : TriangleLower p q Y) : 0 ≤ Strong.total (fee p q Y) :=
  cyclic_sum _ fun i j k =>
    if a : face q i j k = true then h i j k a
    else
      have b : face q j k i = false := ((cyclic_face _ _ _ _).symm.trans (Bool.eq_false_iff.mpr a))
      have c : face q k i j = false := (cyclic_face _ _ _ _).symm.trans b
      have r (x y z : Label) (e : face q x y z = false) :
          fee p q Y x y z = 0 :=
        have eu : face q y x z = false := by
          simpa only [face,Rank.edge_swap q y x,Bool.and_assoc,Bool.and_comm (edge q y z)] using e
        by simp [fee,directed,anglePrice,raw,e,eu]
      by rw [r i j k (Bool.eq_false_iff.mpr a),r j k i b,r k i j c]; simp

theorem summed (s : Census.State Y q) (f : Fan Y q) (h : Correct q p)
    (hf : TriangleLower p q Y) (hn : SingleLower p q Y) :
    0 ≤ pairs (residual p q Y) + π * ∑ k, p.α k :=
  have ne : pairs (p.subsidyBill q Y) ≤ 2 * pairs (restCost p q Y) :=
    (Rank.pairs_mono (p := fun i j => 2*restCost p q Y i j) fun i j hij =>
      if e : edge q i j = true then by simp [Plan.subsidyBill,restCost,e]
      else by simpa only [Plan.subsidyBill,restCost,if_neg e] using hn i j hij (Bool.eq_false_iff.mpr e)
      ).trans_eq (Rank.pairs_scale _ _)
  have rhs := (Rank.pairs_mono (fun i j (_ : i < j) => raw_sum s f h i j)).trans_eq
    (Rank.pairs_add (fun i j => 2*edgeCost p q Y i j) (fun i j => ∑ k, p.term q Y i j k))
  have decomp : pairs (residual p q Y) = pairs (edgeCost p q Y) + pairs (restCost p q Y) :=
    (Rank.pairs_congr (g := fun i j => edgeCost p q Y i j + restCost p q Y i j)
      (fun i j _ => by cases e : edge q i j <;> simp [edgeCost,restCost,e])).trans
      (Rank.pairs_add _ _)
  have hl := (triangle_sum hf).trans_eq (fee_sum s f p)
  have hr := (Plan.coupling_total s f h).trans ne
  by
    rw [Rank.pairs_scale] at rhs
    linarith only [rhs,hr,hl,decomp]


theorem charge_sum (s : Census.State Y q) (p : Plan) :
    pairs (fun i j => chargeAt p i j ⟪Y i,Y j⟫) =
     energy Y - (2/2^30)*pairs (charge p.sheet.F Y) :=
  have eq (i j : Label) : minus ⟪Y i,Y j⟫ = ‖Y i-Y j‖ :=
    have e : ‖Y i-Y j‖^2 = 2-2*⟪Y i,Y j⟫ :=
      (norm_sub_sq_real _ _).trans (by rw [s.minimal.1.2,s.minimal.1.2]; ring)
    by rw [minus, ← e, sqrt_sq (norm_nonneg _)]
  calc
    _ = pairs (fun i j => plain Y i j - (2/2^30)*charge p.sheet.F Y i j) :=
      Rank.pairs_congr fun i j _ => by simp only [chargeAt,eq,plain,kernel,charge,div_mul_eq_mul_div]
    _ = _ := (Rank.pairs_sub _ _).trans (congrArg (energy Y - ·) (Rank.pairs_scale _ _))

theorem lower (s : Census.State Y q) (hb : Compatible Y q) (f : Fan Y q)
    (hn : ¬ Census.Full Y q) (h : Correct q p)
    (hc : StarCheck q p.sheet) (ht : TriangleLower p q Y) (he : SingleLower p q Y) :
    p.budget ≤ energy Y :=
  have hw := admissible_stars s hb hn
  have stars : (∑ i, p.sheet.starLo i) + bonus p.sheet.prices ≤
      pairs (rebate q (actual Y q) p.sheet.prices) :=
    (add_le_add_left
      (sum_le_sum (s := univ) fun i _ => hc.lower i (actual Y q i) (hw.localChoice i))
      _).trans (slack hc.positive hw)
  have hu := summed s f h ht he
  have hz := Rank.zonal_trace p.sheet.F s.minimal.1 (by decide)
  by
    unfold residual at hu
    rw [Rank.pairs_sub, Rank.pairs_sub, charge_sum s p] at hu
    unfold Plan.budget Sheet.total
    linarith only [stars,hu,hz]

end T22.Price.Chart
