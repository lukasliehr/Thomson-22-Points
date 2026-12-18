import T22.SplitLinked

/-! Degree-capped contraction. If all active degrees are at least five,
a noncontractible spoke at a vertex of valence five forces one of its
two neighboring spokes to be contractible. This refines the separating
four-cycle argument in SplitSpoke. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b c : Vertex}

theorem Square.five (q : Square G x y z w) (m : Mesh G)
    (sup : Linked G (support G)) (sep : Separates G)
    (deg : (hood G x).card ≤ 5) (low : ∀ j ∈ support G, 5 ≤ (hood G j).card) :
    ∃ a, G y a = true ∧ Mesh.Good G x a := by
  obtain ⟨P,cl,i,hi,j,hj,pi,pj⟩ := q.split_at m sup sep
  let S := hood G x \ four x y z w
  have size : S.card ≤ 3 := by
    have ht := card_sdiff_add_card_inter (hood G x) (four x y z w)
    rw [q.neighbors m] at ht
    unfold S;omega
  obtain ⟨a,ha,uniq⟩ := singleton_cut size P _ hi _ hj pi pj
  have xa := hood_mem.mp (mem_sdiff.mp ha).1
  have as' := (mem_sdiff.mp ha).2
  have am : a ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev xa),as'⟩
  have sub : hood G a ∩ hood G x ⊆ hood G x ∩ four x y z w := by
    intro k hk
    have ak := hood_mem.mp (mem_inter.mp hk).1
    refine mem_inter.mpr ⟨(mem_inter.mp hk).2,?_⟩
    by_contra kn
    have hm : k ∈ support G \ four x y z w := mem_sdiff.mpr ⟨m.vertex (m.rev ak),kn⟩
    have eq : P k ↔ P a := ⟨cl k a hm am (m.rev ak),cl a k am hm ak⟩
    exact m.distinct ak (uniq k (mem_sdiff.mpr ⟨(mem_inter.mp hk).2,kn⟩) eq).symm
  have hx : hood G a ∩ hood G x = {y,w} := by
    exact (eq_of_subset_of_card_le sub (by rw [q.neighbors m,m.adj _ _ (m.rev xa)])).trans (q.inside m)
  have ya := m.rev (hood_mem.mp (mem_inter.mp (show y ∈ hood G a ∩ hood G x by simp [hx])).1)
  have wa := m.rev (hood_mem.mp (mem_inter.mp (show w ∈ hood G a ∩ hood G x by simp [hx])).1)
  refine ⟨a,ya,?_⟩
  by_contra obstruction
  have sq : ∃ u v, Square G x a u v := by
    have t := mt (fun p => (show Mesh.Good G x a from ⟨xa,p⟩)) obstruction
    push Not at t
    obtain ⟨v,u,va,ux,xv,av,xu,au,vu⟩ := t
    exact ⟨u,v,xa,au,m.rev (Bool.eq_true_of_not_eq_false vu),m.rev xv,xu,av,ux.symm,va.symm⟩
  obtain ⟨c,b,r⟩ := sq
  have by' : b ≠ y := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ ya)))
  have bw : b ≠ w := fun e => Bool.false_ne_true (r.bd.symm.trans (m.rev (e.symm ▸ wa)))
  have bs : b ∈ S := by
    refine mem_sdiff.mpr ⟨hood_mem.mpr (m.rev r.d),?_⟩
    have bz : b ≠ z := fun e => Bool.false_ne_true (q.ac.symm.trans (e ▸ m.rev r.d))
    simp [four,by',bw,bz,m.distinct r.d]
  have cz : c = z := by
    by_contra cn
    have cy : c ≠ y := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ q.a))
    have cw : c ≠ w := fun e => Bool.false_ne_true (r.ac.symm.trans (e.symm ▸ m.rev q.d))
    have cm : c ∈ support G \ four x y z w :=
      mem_sdiff.mpr ⟨m.vertex r.c,by simp [four,r.xz.symm,cy,cw,cn]⟩
    have bm := mem_sdiff.mpr ⟨m.vertex r.d,(mem_sdiff.mp bs).2⟩
    have eq : P b ↔ P a :=
      ⟨fun h => cl _ _ cm am (m.rev r.b) (cl _ _ bm cm (m.rev r.c) h),
       fun h => cl _ _ cm bm r.c (cl _ _ am cm r.b h)⟩
    exact r.yw (uniq _ bs eq).symm
  subst c
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have dl := low a (m.vertex r.b)
  rw [ea,q.size m] at dl
  omega

theorem Mesh.five_near (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (deg : (hood G x).card ≤ 5) (low : ∀ j ∈ support G, 5 ≤ (hood G j).card)
    (xy : G x y = true) (hbad : ¬Mesh.Good G x y) : ∃ a, G y a = true ∧ Mesh.Good G x a := by
  have non : ¬(∀ i j, i ≠ y → j ≠ x → G x i = true → G y i = false →
      G x j = false → G y j = true → G i j = false) := fun k => hbad ⟨xy,k⟩
  push Not at non
  obtain ⟨w,z,wy,zx,xw,yw,xz,yz,nw⟩ := non
  have q : Square G x y z w :=
    ⟨xy,yz,m.rev (Bool.eq_true_of_not_eq_false nw),m.rev xw,xz,yw,zx.symm,wy.symm⟩
  exact q.five m sup sep deg low

theorem Mesh.at_min (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (hx : x ∈ support G) (deg : (hood G x).card ≤ 5)
    (lo : ∀ a ∈ support G, (hood G x).card ≤ (hood G a).card) :
    ∃ v, Mesh.Good G x v := by
  obtain ⟨y,xy⟩ := mem_support.mp hx
  by_contra hbad
  have bad (i) (_e : G x i = true) : ¬ Mesh.Good G x i :=
    fun h => hbad ⟨_,h⟩
  have non : ¬(∀ i j, i ≠ y → j ≠ x → G x i = true → G y i = false →
      G x j = false → G y j = true → G i j = false) := fun k => bad y xy ⟨xy,k⟩
  push Not at non
  obtain ⟨w,z,wy,zx,xw,yw,xz,yz,nw⟩ := non
  have q : Square G x y z w :=
    ⟨xy,yz,m.rev (Bool.eq_true_of_not_eq_false nw),m.rev xw,xz,yw,zx.symm,wy.symm⟩
  obtain ⟨a,b,r,ya,wa,by',bw⟩ := q.spoke m sup sep deg bad
  have ea := center_four m q r.a ya (m.rev r.b) wa
  have dl := lo a (m.vertex r.b)
  rw [ea,q.size m] at dl
  exact (not_le.mpr hn) (orbit_six m sup q r ya wa by' bw dl)

end T22.Split.Layers
