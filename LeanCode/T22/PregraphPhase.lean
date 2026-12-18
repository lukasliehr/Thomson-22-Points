import T22.PregraphForce

/-! Angular prices summed on the actual mesh. Pairing both faces
opposite each inserted edge enforces its supporting-plane inequality. -/
noncomputable section
namespace T22.Pregraph.Data
open Real Finset Rank Rank.TripleSum Rank.Labels Strong
open scoped RealInnerProductSpace
variable (D : Data) (Y : Frame) (i j k : I)

def spoke (i j k : I) := if face Y.q i j k then corner Y i j k else 0
def anglePair (i j : I) := ∑ k, spoke Y i j k

theorem spoke_swap : spoke Y i j k = spoke Y j i k :=
  by simp only [spoke,face,edge_swap Y.q i j, Bool.and_assoc,
    Bool.and_comm (edge Y.q i k) (edge Y.q j k), corner,
    real_inner_comm (Y j) (Y i),angle_swap ⟪Y j,Y i⟫ ⟪Y i,Y k⟫ ⟪Y j,Y k⟫]

theorem angleTotal : pairs (anglePair Y) = 44*π :=
  have hs (i j) : anglePair Y i j = anglePair Y j i :=
    sum_congr rfl fun k _ => spoke_swap Y i j k
  have diag (i) : anglePair Y i i = 0 := by simp [anglePair,spoke,face,edge_diag]
  have h : (∑ i, ∑ j, anglePair Y i j) = 22*(4*π) :=
    calc
      _ = ∑ k, ∑ i, ∑ j, spoke Y i j k := rotate_sum (spoke Y)
      _ = _ := (sum_congr rfl (fun k _ => Price.Fan.angle_sum Y.state Y.fan k)).trans
        (by simp [I])
  have hh : 2 * pairs (anglePair Y) = 22 * (4*π) :=
    by simpa only [diag,sum_const_zero,zero_add] using (split_sum _ hs).symm.trans h
  by linarith only [hh]


def spin (i j k : I) := if face Y.q i j k then Price.Chart.excess (Y i) (Y j) (Y k) else 0
def coefficient (i j : I) :=
  scale D.weak * (if gram Y i j < 0.475 then (0.475-gram Y i j)/0.14 else 0)
def pay (i j k : I) := D.phase (tag Y i j) (tag Y i k) (tag Y j k)

theorem pay_reduce :
    (if i ≠ k ∧ j ≠ k then D.pay Y i j k else 0) =
      scale D.sector * spoke Y i j k - D.coefficient Y i j * spin Y i j k :=
  have h (a : flag Y i k) (b : flag Y j k) : i ≠ k ∧ j ≠ k :=
    ⟨Price.different a,Price.different b⟩
  by simp only [pay,phase,tag,flag,coefficient,spoke,spin,face,bit,corner,Price.Chart.excess,TripleSum.gram] at *
     by_cases a : edge Y.q i k <;> by_cases b : edge Y.q j k <;> by_cases e : edge Y.q i j <;> simp_all
     exact .inl (.inl (by split_ifs <;> rfl))


theorem pay_bound :
    shareSum (D.pay Y) i j ≤ scale D.sector * anglePair Y i j :=
  have h : 0 ≤ D.coefficient Y i j * ∑ k, spin Y i j k :=
    if he : edge Y.q i j then
      if u : TripleSum.gram Y i j < 0.475 then
        have hp : 0 ≤ D.coefficient Y i j :=
          by simp only [coefficient,if_pos u,scale]; positivity
        mul_nonneg hp (Price.Chart.delaunay Y.state Y.fan he u)
      else by simp [coefficient,u]
    else by simp [spin,face,he]
  by simp only [shareSum,pay_reduce,sum_sub_distrib,← mul_sum,anglePair]; exact sub_le_self _ h

theorem pay_total :
    triples (shares (D.pay Y)) ≤ scale D.sector * (44*π) :=
  (share_identity _).symm.trans_le <| (Rank.pairs_mono fun i j _ => D.pay_bound Y i j).trans_eq <|
    (pairs_scale _ _).trans (congrArg (scale D.sector * ·) (angleTotal Y))

#print axioms pay_total

end T22.Pregraph.Data
