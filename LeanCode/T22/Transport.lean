import T22.RankPath
import T22.Minimizer
import T22.Stationary

/-! Relabel a minimizer along an explicit isomorphism, transporting all
common-neighbor counts and the allowed intervals with it. -/
noncomputable section
namespace T22
open scoped RealInnerProductSpace

theorem minimizes.relabel {Y : Config} (h : minimizes Y) (σ : Equiv.Perm (Fin 22)) :
    minimizes (Y ∘ σ) :=
  have eq : congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩
  ⟨admissible_congruent eq h.1, fun X hx => (energy_congruent eq).trans_le (h.2 X hx)⟩

theorem unlabel {X Y : Config} {σ : Equiv.Perm (Fin 22)}
    (h : congruent (Y ∘ σ) X) : congruent Y X :=
  let ⟨R,τ,e⟩ := h
  ⟨R,σ.symm.trans τ, fun i => (congrArg Y (σ.apply_symm_apply i)).symm.trans (e (σ.symm i))⟩

namespace Census
open Rank Rank.Labels

def Iso (q g : ℕ) (σ : Equiv.Perm Label) := ∀ i j, edge g i j = edge q (σ i) (σ j)

variable {q g : ℕ} {σ : Equiv.Perm Label}

theorem Iso.deg (h : Iso q g σ) (i : Label) : degree g i = degree q (σ i) :=
  calc
    _ = ∑ k, (edge g i k).toNat := degree_eq _ _
    _ = ∑ k, (edge q (σ i) k).toNat :=
      (Finset.sum_congr rfl fun k _ => congrArg Bool.toNat (h i k)).trans
        (Equiv.sum_comp σ (fun j => (edge q (σ i) j).toNat))
    _ = _ := (degree_eq _ _).symm

theorem Iso.count (h : Iso q g σ) (i j : Label) :
    common g i j = common q (σ i) (σ j) :=
  calc
    _ = ∑ k, (edge g i k && edge g j k).toNat := common_eq _ _ _
    _ = ∑ k, (edge q (σ i) k && edge q (σ j) k).toNat :=
      (Finset.sum_congr rfl fun k _ => congrArg Bool.toNat (congrArg₂ Bool.and (h i k) (h j k))).trans
        (Equiv.sum_comp σ (fun k => (edge q (σ i) k && edge q (σ j) k).toNat))
    _ = _ := (common_eq _ _ _).symm

variable {Y : Config}

structure Bounds (e : Bool) (d c : ℕ) (t : ℝ) : Prop where
  adjacent : e = true → c = 2
  full : e = true → d = 4 → 0.475 ≤ t
  upper : e = false → t ≤ 0.475
  zero : e = false → c = 0 → t ≤ 0.115
  one : e = false → c = 1 → t ≤ 0.435

theorem ordered (hm : Mesh Y q) (i j : Label) (h : i < j) :
    Bounds (edge q i j) (min (degree q i) (degree q j)) (common q i j) ⟪Y i,Y j⟫ :=
  ⟨hm.adj i j h, hm.full i j h, hm.nonedge i j h, hm.gapZero i j h, hm.gapOne i j h⟩

theorem Iso.bounds (hp : Iso q g σ) (hm : Mesh Y q) (i j : Label) (h : i < j) :
    Bounds (edge g i j) (min (degree g i) (degree g j)) (common g i j) ⟪Y (σ i),Y (σ j)⟫ :=
  have hh : Bounds (edge q (σ i) (σ j)) (min (degree q (σ i)) (degree q (σ j)))
      (common q (σ i) (σ j)) ⟪Y (σ i),Y (σ j)⟫ :=
    (lt_or_gt_of_ne (σ.injective.ne h.ne)).elim (ordered hm _ _) fun l =>
      by rw [edge_swap, min_comm, common_swap, real_inner_comm]; exact ordered hm _ _ l
  by simpa only [hp i j,hp.deg,hp.count] using hh

theorem Iso.transport (hp : Iso q g σ) (hm : Mesh Y q) : Mesh (Y ∘ σ) g :=
  ⟨⟨fun i => (hp.deg i).symm ▸ hm.deg (σ i), fun i j e => (hp.bounds hm i j e).adjacent⟩,
   fun i j h => hm.cap (σ i) (σ j) (σ.injective.ne h),
   fun i j h => hm.edgeLo _ _ ((hp i j).symm.trans h),
   fun i j e => (hp.bounds hm i j e).full, fun i j e => (hp.bounds hm i j e).upper,
   fun i j e => (hp.bounds hm i j e).zero, fun i j e => (hp.bounds hm i j e).one⟩

end Census
end T22
