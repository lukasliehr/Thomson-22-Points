import T22.FaceMarkedLedger
import T22.LocalRimTotal
import T22.MomentGatePositive

/-! Compare the ascending triples with the actual marked pairing.
The common sums use the same witness and the same full product bands. -/
noncomputable section
namespace T22.Labelled.Seal.Marked.Piece
open Finset Unordered CAP.ThreePoint
open Moment.Marked Rank.TripleSum
open scoped RealInnerProductSpace

theorem kernel_price (g : Marked) {Y : Config} (ha : admissible Y) :
    triples (tri (g.forms.roots Y) (g.forms.shares Y)) -
      rootConst (g.forms.roots Y) - trace (g.forms.zonal Y) ≤
    Rank.pairs (K (g.forms.roots Y) (g.forms.shares Y) (g.forms.zonal Y) (extras Zero Y)) := by
  let S := g.forms.roots Y
  let A := g.forms.shares Y
  let Z := g.forms.zonal Y
  have hk : K S A Z (extras Zero Y) = fun i j =>
      Rank.TripleSum.shareSum A i j + rootPair S i j + 2*Z i j := by
    funext i j
    simp only [K,allocated,diagonal,rootPair,Rank.TripleSum.shareSum,extras,Zero,
      Polynomial.eval_zero,sub_zero]
    ring
  have ht : tri S A = fun i j k => shares A i j k - rootMixed S i j k := by
    funext i j k
    have swap := root_swap g.forms Y
    unfold tri rootMixed shares
    simp only [S,swap i k j,swap j k i,swap k j i]
    ring
  have h₁ : 0 ≤ rootConst S + Rank.pairs (rootPair S) + triples (rootMixed S) :=
    (sum_nonneg fun i _ => g.forms.roots_nonneg ha i).trans_eq (root_identity S).symm
  have h₂ : 0 ≤ trace Z + 2 * Rank.pairs Z :=
    (g.forms.zonal_nonneg ha).trans_eq (Rank.split_sum Z (zonal_swap g.forms Y))
  have e : triples (tri S A) = triples (shares A) - triples (rootMixed S) := by
    rw [ht]
    simp only [triples,← sum_sub_distrib,ite_sub_ite,sub_zero]
  change triples (tri S A) - rootConst S - trace Z ≤ Rank.pairs (K S A Z (extras Zero Y))
  rw [hk,e,Rank.pairs_add,Rank.pairs_add,Rank.pairs_scale,share_identity]
  linarith only [h₁,h₂]

end T22.Labelled.Seal.Marked.Piece
