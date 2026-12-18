import T22.RankRoots
import T22.ForceAnchors

/-! The angular test includes order zero. The rank tests use the same
pointwise expansion, starting at order one. -/
namespace T22.ForceLocal
noncomputable section
open Finset T22.Rank T22.Rank.TripleSum T22.Rank.Zonal CAP.ThreePoint
abbrev Products := T22.Rank.Pairs

theorem account {Y : Config} (s M c g : Triple) (R Z e eps : Pairs) (C0 Z0 : ℝ)
    (hR : 0 ≤ C0 + pairs R + triples M)
    (hZ : 0 ≤ Z0 + pairs Z)
    (hp : ∀ i j, i < j → shareSum s i j + R i j + Z i j ≤
      ‖Y i - Y j‖⁻¹ + e i j + eps i j)
    (ht : ∀ i j k, i < j → j < k → c i j k + M i j k ≤
      shares s i j k + g i j k) :
    triples c - C0 - Z0 - pairs eps ≤ energy Y + pairs e + triples g := by
  have a := pairs_mono (m := fun i j => shareSum s i j + R i j + Z i j)
    (p := fun i j => ‖Y i - Y j‖⁻¹ + e i j + eps i j) hp
  have b := triples_mono (f := fun i j k => c i j k + M i j k)
    (g := fun i j k => shares s i j k + g i j k) ht
  simp only [pairs_add, share_identity, triples_add] at a b
  change _ ≤ pairs (fun i j => ‖Y i - Y j‖⁻¹) + pairs e + triples g
  linarith only [a, b, hR, hZ]

structure FullRoots where
  count : ℕ
  rank : ℕ
  amp : I → Fin count → Fin rank → I → ℝ

def FullRoots.S (A : FullRoots) (Y : Config) (i j k : I) : ℝ :=
  ∑ m, ∑ r, A.amp i m r j * A.amp i m r k * Q m (gram Y i j) (gram Y i k) (gram Y j k)

theorem FullRoots.pos (A : FullRoots) {Y : Config} (ha : admissible Y) :
    0 ≤ rootConst (A.S Y) + pairs (rootPair (A.S Y)) + triples (rootMixed (A.S Y)) := by
  rw [root_identity]
  refine sum_nonneg fun i _ => ?_
  unfold FullRoots.S
  rw [rotate_sum]
  refine sum_nonneg fun m _ => ?_
  rw [rotate_sum]
  exact sum_nonneg fun r _ => Q_nonneg ha i m (A.amp i m r)


end
end T22.ForceLocal
