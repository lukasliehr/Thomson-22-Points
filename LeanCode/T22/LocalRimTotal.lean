import T22.LocalRimBalance
import T22.RefStrongDeviation
import T22.RankTriples

/-! An exact sum over ascending triples. The angular star constants
cancel, the two hinge sides are paired and only the transfers to the
pair ledger remain. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Extra
open Moment Moment.Marked Strong Rank.Labels Rank.TripleSum Finset MvPolynomial
open scoped RealInnerProductSpace

variable (E : Extra) {Y : Config} {q w : ℕ}

theorem star_balance (s : Setup Y q w) :
    Rank.pairs (fun i j => around q i j (E.starTerm q Y i j)) = 0 := by
  let f := fun i j k => if face q i j k then E.starTerm q Y i j k else 0
  have he (i j : Label) : around q i j (E.starTerm q Y i j) =
      around q j i (E.starTerm q Y j i) := by
    refine sum_congr rfl fun k _ => ?_
    have h : face q i j k = face q j i k := by
      simp only [face,Rank.edge_swap q j i]; ac_rfl
    simp only [h,starTerm,corner,angle,real_inner_comm (Y i) (Y j),
      mul_comm ⟪Y i,Y k⟫ ⟪Y j,Y k⟫,
      mul_comm (Real.sqrt (1-⟪Y i,Y k⟫^2)) (Real.sqrt (1-⟪Y j,Y k⟫^2))]
  have hd (i : Label) : around q i i (E.starTerm q Y i i) = 0 := by
    simp [around,face,Rank.edge_diag]
  have hk (k : Label) : (∑ i, ∑ j, f i j k) = 0 := by
    have hu (i j : Label) : f i j k =
        (wt (E.star k true) - wt (E.star k false)) *
          ((if face q i j k then corner Y i j k else 0) -
          (2*Real.pi/Rank.degree q k) * (if face q i j k then 1 else 0)) := by
      unfold f starTerm; split <;> simp
    simp only [hu,← mul_sum,sum_sub_distrib,Price.Fan.angle_sum s.s s.f k,
      Seal.incidence s.s.toValidCounts k]
    have hp : 0 < (Rank.degree q k:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (s.s.deg k).1)
    field_simp
    ring
  have ht := Rank.split_sum (fun i j => around q i j (E.starTerm q Y i j)) he
  have h₀ : (∑ i, ∑ j, around q i j (E.starTerm q Y i j)) = 0 :=
    (Rank.rotate_sum f).trans (sum_eq_zero fun k _ => hk k)
  rw [h₀] at ht
  simp only [hd,sum_const_zero,zero_add] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)

theorem item_balance (s : Setup Y q w) :
    triples (shares (E.item q w Y)) ≤ Rank.pairs (E.transfer.price w Y q) := by
  have he (i j : Label) :
      shareSum (E.item q w Y) i j = around q i j (E.starTerm q Y i j) +
        around q i j (E.edgeTerm q w Y i j) := by
    rw [shareSum,around,around,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases a : i = k
    · simp [a,face,Rank.edge_diag]
    by_cases b : j = k
    · simp [b,face,Rank.edge_diag]
    simp only [item,a,b,ne_eq,not_false_eq_true,and_self,if_true]
    split <;> simp
  rw [← share_identity,show shareSum (E.item q w Y) = _ from
    funext fun i => funext fun j => he i j]
  rw [Rank.pairs_add,E.star_balance s,zero_add]
  exact Rank.pairs_mono (fun _ _ h => E.edge_bound s h)

def amount (q w : ℕ) (Y : Config) (i j k : Label) :=
  if face q i j k then eval (triple w Y i j k) (E.poly q w i j k (split Y i j k)) else 0

theorem bound (s : Setup Y q w) (i j k : Label) :
    E.amount q w Y i j k ≤ shares (E.item q w Y) i j k := by
  by_cases hf : face q i j k = true
  · have h₂ := (reverse_face q i j k).symm.trans hf
    have h₃ := (cyclic_face q i j k).symm.trans hf
    let u := triple w Y i j k
    let x := Code.point w i j 0
    let y := Code.point w i k 1
    let z := Code.point w j k 2
    let p := split Y i j k
    have hx : x.atV u = ⟪Y i,Y j⟫ := (segment w i j).eval_affine rfl
    have hy : y.atV u = ⟪Y i,Y k⟫ := (segment w i k).eval_affine rfl
    have hz : z.atV u = ⟪Y j,Y k⟫ := (segment w j k).eval_affine rfl
    have l := live s hf
    have a := E.side_le s hf u x y z (Code.axis 0) (spot 0 1 p) hx hy hz
      (Code.v_ax _ _) l.first
    have b := E.side_le s h₂ u y x z (Code.axis 1) (spot 1 0 p) hy hx
      (hz.trans (real_inner_comm _ _)) (Code.v_ax _ _)
      (by rw [real_inner_comm (Y j) (Y k)]; exact l.second)
    have c := E.side_le s h₃ u z x y (Code.axis 2) (spot 2 0 p) hz
      (hx.trans (real_inner_comm _ _)) (hy.trans (real_inner_comm _ _)) (Code.v_ax _ _)
      (by rw [real_inner_comm (Y i) (Y j),real_inner_comm (Y i) (Y k)]; exact l.third)
    have hd := Code.cost_nn u (E.localSq i j k p) p x y z
      (by rw [hx,hy,hz]; exact l) (by rw [hx,hy,hz]; exact shifted_nonneg s hf)
    rw [amount,if_pos hf,shares]
    change (E.expr q w i j k p).atV u ≤ _
    simp only [expr,Code.v_sub,Code.v_add]
    exact (sub_le_self _ hd).trans (add_le_add (add_le_add a b) c)
  · simp [amount,shares,item,hf,← reverse_face q i j k,← cyclic_face q i j k]

theorem extra_total (s : Setup Y q w) :
    triples (E.amount q w Y) ≤ Rank.pairs (E.transfer.price w Y q) :=
  (triples_mono fun i j k _ _ => E.bound s i j k).trans (E.item_balance s)

end T22.Labelled.Seal.Marked.Extra
