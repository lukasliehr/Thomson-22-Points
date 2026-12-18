import T22.PriceActual

/-! Common contacts survive exactly when both incident spokes survive.
Consequently the same loss count occurs in the path intervals and the star
prices, including for nonedges of the completed mesh. -/
noncomputable section
namespace T22.Price
open Finset Rank Rank.Labels
open scoped RealInnerProductSpace

abbrev allPaths (q : ℕ) (i j : Label) := Rank.neighbors q i ∩ Rank.neighbors q j
abbrev direct (Y : Config) (i j : Label) :=
  DrawingCounts.neighbors Y i ∩ DrawingCounts.neighbors Y j

variable {q : ℕ} {Y : Config} {i j v : Label}

theorem mem_allPaths :
    v ∈ allPaths q i j ↔ edge q v i = true ∧ edge q v j = true :=
  mem_inter.trans (and_congr
    ((neighbor q i v).trans (congrArg (· = true) (edge_swap q i v)).to_iff)
    ((neighbor q j v).trans (congrArg (· = true) (edge_swap q j v)).to_iff))

theorem mem_direct :
    v ∈ direct Y i j ↔
    (v ≠ i ∧ 0.475 ≤ ⟪Y v,Y i⟫) ∧ (v ≠ j ∧ 0.475 ≤ ⟪Y v,Y j⟫) := by
  simp only [direct, mem_inter, DrawingCounts.mem_neighbors, real_inner_comm (Y v) (Y i),
    real_inner_comm (Y v) (Y j)]

theorem good_path (h : v ∈ allPaths q i j) :
    v ∈ direct Y i j ↔ 0.475 ≤ ⟪Y v,Y i⟫ ∧ 0.475 ≤ ⟪Y v,Y j⟫ :=
  let ⟨a,b⟩ := mem_allPaths.mp h
  mem_direct.trans (and_congr (and_iff_right (different a)) (and_iff_right (different b)))

theorem loss_eq (Y : Config) (q : ℕ) (i j : Label) :
    lostSet q (actual Y q) i j = allPaths q i j \ direct Y i j :=
  Finset.ext fun v => mem_lost.trans <| Iff.trans
    (show touches q v (actual Y q v) i j ↔ v ∈ allPaths q i j ∧ v ∉ direct Y i j from
      ⟨fun ⟨e,f,m⟩ =>
        have h := mem_allPaths.mpr ⟨e,f⟩
        ⟨h,fun a => m.elim
          (fun k => (inserted.mp k).2.not_ge ((good_path h).mp a).1)
          (fun k => (inserted.mp k).2.not_ge ((good_path h).mp a).2)⟩,
       fun ⟨h,a⟩ =>
        let ⟨e,f⟩ := mem_allPaths.mp h
        ⟨e,f,(lt_or_ge ⟪Y v,Y i⟫ 0.475).elim
          (fun t => Or.inl (inserted.mpr ⟨e,t⟩))
          (fun t => Or.inr (inserted.mpr ⟨f,lt_of_not_ge fun z => a ((good_path h).mpr ⟨t,z⟩)⟩))⟩⟩)
    mem_sdiff.symm

theorem direct_sub (hy : Census.State Y q) (i j : Label) :
    direct Y i j ⊆ allPaths q i j :=
  inter_subset_inter (subset hy i) (subset hy j)

theorem lost_eq (hy : Census.State Y q) (i j : Label) :
    lost q (actual Y q) i j + DrawingCounts.common Y i j = Rank.common q i j :=
  (congrArg (· + (direct Y i j).card) (congrArg Finset.card (loss_eq Y q i j))).trans
    ((card_sdiff_add_card_eq_card (direct_sub hy i j)).trans (common_card q i j))

theorem inserted_keeps (hy : Census.State Y q) (h : j ∈ actual Y q i) :
    lost q (actual Y q) i j = 0 :=
  let ⟨e,b⟩ := inserted.mp h
  have rev := inserted.mp (reverse.mp h)
  have sub : allPaths q i j ⊆ direct Y i j := fun v hv =>
    let ⟨vi,vj⟩ := mem_allPaths.mp hv
    have iv := (edge_swap q i v).trans vi
    have jv := (edge_swap q j v).trans vj
    (good_path hv).mpr
      ⟨(hy.independent i j v e iv jv b).trans_eq (real_inner_comm _ _),
       (hy.independent j i v rev.1 jv iv rev.2).trans_eq (real_inner_comm _ _)⟩
  card_eq_zero.mpr ((loss_eq _ _ _ _).trans (sdiff_eq_empty_iff_subset.mpr sub))

end T22.Price
