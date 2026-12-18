import T22.FaceSupport

noncomputable section
namespace T22.Face

theorem candidate_pair_faces {t : ℝ}
    (ht : t ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) (hu : ∀ i, ‖P t i‖ = 1) :
    supportSets (P t) 2 = (pairFaces : Set (Finset Label)) :=
  Set.ext fun s => Iff.intro
    (fun hs =>
      have ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hs.1
      have hi : i ∈ s := by simp [he]
      have hj : j ∈ s := by simp [he]
      he.symm ▸ Finset.mem_coe.mpr (covers_pair i j (support_clique ht hs hi hj hij)))
    (fun hs =>
      have hmem : s ∈ (pairs.map pairFin).toFinset := hs
      have ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      have h := good_pairs p hp
      e ▸ expose_pair (cells ht) hu p.1 p.2 h.1 h.2)

theorem candidate_tri_faces {t : ℝ}
    (ht : t ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    supportSets (P t) 3 = (triFaces : Set (Finset Label)) :=
  Set.ext fun s => Iff.intro
    (fun hs =>
      have ⟨i,j,k,hij,hik,hjk,he⟩ := Finset.card_eq_three.mp hs.1
      have hi : i ∈ s := by simp [he]
      have hj : j ∈ s := by simp [he]
      have hk : k ∈ s := by simp [he]
      have h₁ := support_clique ht hs hi hj hij
      have h₂ := support_clique ht hs hi hk hik
      have h₃ := support_clique ht hs hj hk hjk
      he.symm ▸ Finset.mem_coe.mpr (covers_tri i j k h₁ h₂ h₃))
    (fun hs =>
      have hmem : s ∈ (triples.map triFin).toFinset := hs
      have ⟨t,htr,e⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
      e ▸ expose_tri (cells ht) t.1 t.2.1 t.2.2 (good_triples t htr) (faces_ok t htr))

theorem candidate_large_faces {t : ℝ}
    (ht : t ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000))
    (n : ℕ) (hn : 4 ≤ n) : supportSets (P t) n = ∅ :=
  Set.eq_empty_of_forall_notMem fun s hs =>
    have hcard : 3 < s.card := hs.1.symm ▸ hn
    have ⟨i,j,k,l,hi,hj,hk,hl,hij,hik,hil,hjk,hjl,hkl⟩ :=
      Finset.three_lt_card_iff.mp hcard
    four_impossible i j k l
      (support_clique ht hs hi hj hij) (support_clique ht hs hi hk hik)
      (support_clique ht hs hj hk hjk) (support_clique ht hs hi hl hil)
      (support_clique ht hs hj hl hjl) (support_clique ht hs hk hl hkl)

end T22.Face

namespace T22
open Face
open scoped Classical

theorem faces_as_support (s : ℝ) {n : ℕ} (hn : 0 < n) :
    (↑((faces s).filter fun S => S.card = n) : Set (Finset Label)) = supportSets (P s) n :=
  Set.ext fun S => Iff.intro
    (fun h =>
      have ⟨hm, hc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp h)
      have ⟨_,v,b,hv,hle,he⟩ := (Finset.mem_filter.mp hm).2
      ⟨hc,v,b,hv,fun i => ⟨hle i, he i⟩⟩)
    (fun h =>
      have ⟨hc,v,b,hv,hmax⟩ := h
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ S),
         Finset.card_pos.mp (hc.symm ▸ hn),v,b,hv,fun i => (hmax i).1,fun i => (hmax i).2⟩,
        hc⟩))

/-- Exact exposed edge and facet counts and absence of larger exposed faces,
uniformly over the parameter interval. -/
theorem face_counts {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000))
    (hu : ∀ i, ‖P s i‖ = 1) :
    ((faces s).filter fun S => S.card = 2).card = 60 ∧
    ((faces s).filter fun S => S.card = 3).card = 40 ∧
    ∀ S ∈ faces s, S.card ≤ 3 :=
  have h₂ : (faces s).filter (fun S => S.card = 2) = pairFaces :=
    Finset.coe_injective ((faces_as_support s (by decide : 0 < 2)).trans (candidate_pair_faces hs hu))
  have h₃ : (faces s).filter (fun S => S.card = 3) = triFaces :=
    Finset.coe_injective ((faces_as_support s (by decide : 0 < 3)).trans (candidate_tri_faces hs))
  ⟨(congrArg Finset.card h₂).trans count_pairs,
   (congrArg Finset.card h₃).trans count_triples,
   fun S hS => le_of_not_gt fun h =>
     have hn : 0 < S.card := lt_trans (by decide : 0 < 3) h
     have hm : S ∈ (↑((faces s).filter fun T => T.card = S.card) : Set (Finset Label)) :=
       Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hS,rfl⟩)
     Set.notMem_empty S (((faces_as_support s hn).trans (candidate_large_faces hs S.card h)).le hm)⟩

end T22
