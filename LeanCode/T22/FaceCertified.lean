import T22.FaceOuter

/-! A18. Preserve the actual flags, contact degrees and supporting planes. -/
noncomputable section
open Finset T22.DrawingCounts
open scoped RealInnerProductSpace
namespace T22.Drawing

structure Eligible (T : Atlas) (q : ℕ) : Prop where
  encode : Encodes T q
  sphere : T.Sphere
  tri : T.Pure
  darts : ∑ i, T.degree i = 120
  four : T.fours ≤ 5
  defect : T.fours + T.surplus ≤ 17
  deg (i : Label) : 4 ≤ T.degree i ∧ T.degree i ≤ 10

structure Certified (Y : Config) (T : Atlas) (q : ℕ) : Prop extends Rank.Mesh Y q where
  gaps : Gaps Y
  lower (i) : 4 ≤ degree Y i
  complete (i j) : i ≠ j → 0.475 ≤ ⟪Y i,Y j⟫ → T.edge i j
  strict (i j) : i ≠ j → ¬ T.edge i j → ⟪Y i,Y j⟫ < 0.475
  independent (i j k) : T.edge i j → T.edge i k → T.edge j k →
    ⟪Y i,Y j⟫ < 0.475 → 0.475 ≤ ⟪Y i,Y k⟫
  height (i j k) : T.edge i j → T.edge i k → T.edge j k →
    ∃ (v : V) (d : ℝ), ‖v‖ = 1 ∧ 0.817 < d ∧
      ⟪v,Y i⟫ = d ∧ ⟪v,Y j⟫ = d ∧ ⟪v,Y k⟫ = d ∧
      (⟪Y i,Y j⟫ < 0.475 → ∀ z, T.edge i z → T.edge j z → ⟪v,Y z⟫ ≤ d)

def TrianglesHigh (Y : Config) : Prop :=
  ∀ i j k, Adj Y i j → Adj Y i k → Adj Y j k →
    ∃ (v : V) (d : ℝ), ‖v‖ = 1 ∧ 0.817 < d ∧
      ⟪v,Y i⟫ = d ∧ ⟪v,Y j⟫ = d ∧ ⟪v,Y k⟫ = d

variable {E F : Type} [Fintype E] {Y : Config} {M : Map E F} {T : Atlas} {d : ℕ}
    {h : Contacts Y M} {i j k : Label}

theorem Completed.diag_plane (r : Completed h T d) (ij : T.edge i j)
    (ik : T.edge i k) (jk : T.edge j k) (hd : DiagData Y i j) :
    ∃ (v : V) (e : ℝ), ‖v‖ = 1 ∧ 0.817 < e ∧
      ⟪v,Y i⟫ = e ∧ ⟪v,Y j⟫ = e ∧ ⟪v,Y k⟫ = e ∧
      ∀ z, T.edge i z → T.edge j z → ⟪v,Y z⟫ ≤ e :=
  have ⟨a,b,ne,ia,ja,ib,jb,hab,hba⟩ := hd
  have sub : ({a,b} : Finset Label) ⊆ T.nbr i ∩ T.nbr j :=
    insert_subset (mem_inter.mpr ⟨Atlas.mem_nbr.mpr (r.path.mono ia),Atlas.mem_nbr.mpr (r.path.mono ja)⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨Atlas.mem_nbr.mpr (r.path.mono ib),
        Atlas.mem_nbr.mpr (r.path.mono jb)⟩))
  have eq := eq_of_subset_of_card_le sub ((Atlas.common_le r.sphere.toRegular ij).trans (by simp [ne]))
  have pick (z) (iz : T.edge i z) (jz : T.edge j z) : z = a ∨ z = b :=
    have hm : z ∈ ({a,b} : Finset Label) :=
      eq.symm ▸ mem_inter.mpr ⟨Atlas.mem_nbr.mpr iz,Atlas.mem_nbr.mpr jz⟩
    by simpa using hm
  (pick k ik jk).elim
    (fun ka =>
      have ⟨n,e,hn,he,hi,hj,ha,hb⟩ := hab
      ⟨n,e,hn,he,hi,hj,ka.symm ▸ ha,fun z iz jz =>
        (pick z iz jz).elim (fun eq => eq.symm ▸ ha.le) (fun eq => eq.symm ▸ hb)⟩)
    (fun kb =>
      have ⟨n,e,hn,he,hi,hj,hb,ha⟩ := hba
      ⟨n,e,hn,he,hi,hj,kb.symm ▸ hb,fun z iz jz =>
        (pick z iz jz).elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb.le)⟩)

theorem Completed.certify (r : Completed h T d) (st : Supported Y T) (hi : TrianglesHigh Y)
    (ha : admissible Y) (reg : h.atlas.Regular) (hd : Degrees Y)
    (sec : Sectors h.atlas) (g : Gaps Y) :
    Certified Y T (code T) :=
  have cmp (i j) (hne : i ≠ j) (hij : 0.475 ≤ ⟪Y i,Y j⟫) : T.edge i j :=
    have e : Adj Y i j := mem_neighbors.mpr ⟨hne.symm,hij⟩
    r.path.mono e
  ⟨r.mesh reg hd sec g (encodes_code r.sphere.toRegular) (st.floor ha),g,hd.lower,cmp,
   fun i j ne e => lt_of_not_ge (fun hij => e (cmp i j ne hij)),
   fun _ _ _ ij ik jk lt =>
     (mem_neighbors.mp (r.path.independent r.sphere.toRegular ij
        (fun e => lt.not_ge (mem_neighbors.mp e).2) ik jk)).2,
   fun i j k ij ik jk => (st i j ij).elim
     (fun a =>
       have no : ¬ ⟪Y i,Y j⟫ < 0.475 := (mem_neighbors.mp a).2.not_gt
       (st i k ik).elim
        (fun b => (st j k jk).elim
         (fun c =>
           have ⟨v,e,u,l,vi,vj,vk⟩ := hi _ _ _ a b c
           ⟨v,e,u,l,vi,vj,vk,fun t => (no t).elim⟩)
         (fun c =>
           have ⟨v,e,u,l,vj,vk,vi,_⟩ := r.diag_plane jk (r.sphere.rev ij) (r.sphere.rev ik) c
           ⟨v,e,u,l,vi,vj,vk,fun t => (no t).elim⟩))
        (fun b =>
          have ⟨v,e,u,l,vi,vk,vj,_⟩ := r.diag_plane ik ij (r.sphere.rev jk) b
          ⟨v,e,u,l,vi,vj,vk,fun t => (no t).elim⟩))
     (fun a =>
       have ⟨v,e,u,l,vi,vj,vk,f⟩ := r.diag_plane ij ik jk a
       ⟨v,e,u,l,vi,vj,vk,fun _ => f⟩)⟩

theorem Completed.eligible (r : Completed h T d) (reg : h.atlas.Regular) (hd : Degrees Y)
    (sec : Sectors h.atlas) (hc : nDeg Y 4 + nDeg Y 7 ≤ 5) : Eligible T (code T) :=
  have b := r.budget hd hc
  ⟨encodes_code r.sphere.toRegular,r.sphere,r.triangles,r.darts,b.1,b.2,r.degree_range reg hd sec⟩

end T22.Drawing
