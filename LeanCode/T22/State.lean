import T22.Marks
import T22.FaceReduction
import T22.Candidate

/-! The graph code, labelling, geometric information and numerical tests
at every step refer to the same ordered set of points. -/
noncomputable section
namespace T22.Census
open Rank.Labels DrawingCounts
open scoped RealInnerProductSpace

structure State (Y : Config) (g : ℕ) : Prop extends Rank.Mesh Y g where
  minimal : minimizes Y
  bound : energy Y ≤ ceiling
  lower (i) : 4 ≤ degree Y i
  strict (i j) : i ≠ j → ⟪Y i,Y j⟫ < 0.795
  includes (i j) : i ≠ j → 0.475 ≤ ⟪Y i,Y j⟫ → edge g i j = true
  independent (i j k) : edge g i j = true → edge g i k = true → edge g j k = true →
    ⟪Y i,Y j⟫ < 0.475 → 0.475 ≤ ⟪Y i,Y k⟫
  height (i j k) : edge g i j = true → edge g i k = true → edge g j k = true →
    ∃ (v : V) (d : ℝ), ‖v‖ = 1 ∧ 0.817 < d ∧
      ⟪v,Y i⟫ = d ∧ ⟪v,Y j⟫ = d ∧ ⟪v,Y k⟫ = d ∧
      (⟪Y i,Y j⟫ < 0.475 → ∀ z, edge g i z = true → edge g j z = true → ⟪v,Y z⟫ ≤ d)

variable {q g : ℕ} {Y : Config} {T : Drawing.Atlas} {σ : Equiv.Perm Vertex}

theorem lower_relabel (σ : Equiv.Perm Vertex) (h : ∀ i, 4 ≤ degree Y i) (i : Vertex) :
    4 ≤ degree (Y ∘ σ) i :=
  have sub : neighbors Y (σ i) ⊆ (neighbors (Y ∘ σ) i).image σ :=
    fun j hj =>
      let ⟨ne,a⟩ := mem_neighbors.mp hj
      Finset.mem_image.mpr ⟨σ.symm j,mem_neighbors.mpr
        ⟨fun e => ne ((σ.apply_symm_apply j).symm.trans (congrArg σ e)),
         by simpa only [Function.comp_apply,σ.apply_symm_apply] using a⟩,
        σ.apply_symm_apply j⟩
  ((h (σ i)).trans (Finset.card_le_card sub)).trans Finset.card_image_le

theorem prepare (hm : minimizes Y) (hu : energy Y ≤ ceiling)
    (he : Drawing.Eligible T q) (hc : Drawing.Certified Y T q) (h : Iso q g σ) :
    State (Y ∘ σ) g :=
  have e (i j : Vertex) : edge g i j = true ↔ T.edge (σ i) (σ j) :=
    (congrArg (· = true) (h i j)).to_iff.trans (he.encode _ _)
  have eq : congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩
  ⟨h.transport hc.toMesh, hm.relabel σ, (energy_congruent eq).trans_le hu,
   lower_relabel σ hc.lower, fun _ _ ne => hc.gaps.cap _ _ (σ.injective.ne ne),
   fun i j ne c => (e i j).mpr (hc.complete _ _ (σ.injective.ne ne) c),
   fun i j k a b c => hc.independent _ _ _ ((e i j).mp a) ((e i k).mp b) ((e j k).mp c),
   fun i j k a b c =>
     let ⟨v,d,hv,hd,hi,hj,hk,ht⟩ :=
       hc.height _ _ _ ((e i j).mp a) ((e i k).mp b) ((e j k).mp c)
     ⟨v,d,hv,hd,hi,hj,hk,fun u z f l => ht u (σ z) ((e i z).mp f) ((e j z).mp l)⟩⟩

def Full (Y : Config) (g : ℕ) := ∀ i j, edge g i j = true → 0.475 ≤ ⟪Y i,Y j⟫

end T22.Census
