import T22.RefPair

/-! Reduce the 9,240 directed triple tests to 1,540. Only real-valued
bounds and billed magnitudes need to be permuted. No assumption about
invariance of the rounded Gram factors under a spatial symmetry is used. -/

noncomputable section
namespace T22.Labelled.Unordered
open Residual Factory
open scoped RealInnerProductSpace

abbrev S : Sheet := sheet (forms candidate)
abbrev E := penaltyExtra Reference.center

theorem Q_swap (u v w : ℝ) : ∀ n, Rank.Zonal.Q n u v w = Rank.Zonal.Q n v u w
  | 0 => rfl
  | 1 => by simp [Rank.Zonal.Q,mul_comm]
  | n+2 => by rw [Rank.Zonal.Q_step,Rank.Zonal.Q_step,Q_swap u v w (n+1),Q_swap u v w n,
      mul_comm u v,mul_comm (1-u^2)]

theorem root_swap (D : Data) (Y : Config) (i j k : Label) : D.roots Y i j k = D.roots Y i k j :=
  Finset.sum_congr rfl fun l _ =>
    let A := D.block i l
    let T := A.table Y i
    have h := (A.positive.mul_mul_conjTranspose_same T).isHermitian.apply j k
    have e : (T * A.F * T.conjTranspose) j k = (T * A.F * T.conjTranspose) k j :=
      by simpa only [star_trivial] using h.symm
    congrArg₂ (· * ·) e ((Q_swap _ _ _ l.val).trans
      (congrArg (Rank.Zonal.Q l.val ⟪Y i,Y k⟫ ⟪Y i,Y j⟫) (real_inner_comm _ _)))

theorem zonal_swap (D : Data) (Y : Config) (i j : Label) : D.zonal Y i j = D.zonal Y j i :=
  Finset.sum_congr rfl fun l _ =>
    have e : D.Z l i j = D.Z l j i := by simpa only [star_trivial] using ((D.psd l).isHermitian.apply i j).symm
    congrArg₂ (· * ·) e (congrArg (Rank.Zonal.P l.val) (real_inner_comm _ _))

set_option maxHeartbeats 15000000
set_option maxRecDepth 16000

theorem symmetric_shares : ∀ i j k : Label, lookup shareLink i j k.val = lookup shareLink j i k.val :=
  by decide +kernel

theorem symmetric_tails : ∀ i j k : Label,
    trail i j k / 8 = trail j i k / 8 ∧ trail i j k / 8 = trail i k j / 8 :=
  by decide +kernel

theorem symmetric_pairs : ∀ i j : Label,
    CAP.slot 8 routes (i.val*22+j.val) = CAP.slot 8 routes (j.val*22+i.val) :=
  by decide +kernel

theorem segment_swap (i j : Label) : Reference.segment i j = Reference.segment j i :=
  by simp only [Reference.segment,min_comm i j,max_comm i j]

theorem share_swap (Y : Config) (i j k : Label) :
    S.data.shares Y i j k = S.data.shares Y j i k :=
  have e : sharePoly i j k = sharePoly j i k := by
    simp only [sharePoly,segment_swap i j,shareWord,symmetric_shares i j k]
  congrArg₂ (fun p : Uni => fun x => Polynomial.eval x p) e (real_inner_comm _ _)

theorem c_swap (i j k : Label) : S.c i j k = S.c j i k ∧ S.c i j k = S.c i k j :=
  have eq (a b c : Label) :
      S.c a b c = ((tripleRow a b c).pos - ((tripleRow a b c).neg +
        ((tripleRow a b c).mass 285 : ℝ))) / (tripleRow a b c).den :=
    floor_eq (tripleRow a b c) (tPowers a b c)
  by simp only [eq,tripleRow,(symmetric_tails i j k).1.symm,(symmetric_tails i j k).2.symm,and_self]

theorem loss_swap (i j : Label) : S.ε i j = S.ε j i :=
  have e : pairRow i j = pairRow j i := congrArg (get Residual.pairs) (symmetric_pairs i j)
  congrArg₂ loss (congrArg (fun r => (Residual.rem r pPowers).floor) e)
    (congrArg (fun a : Reference.Segments => a.dist.lo) (segment_swap i j))

end T22.Labelled.Unordered
