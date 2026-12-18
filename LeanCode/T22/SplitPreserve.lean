import T22.SplitMerge
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

/-! Adapted to 22 labels from the server proofs in Thomson17-Verify, modules ContractFold ContractTransfer ContractThin ContractThick ContractOct. -/


/-! An induced cycle in the quotient graph separates the two sides.
Expand the merged vertex into one or two of its original endpoints.
Only the case of two exclusive neighbors needs the two-vertex expansion. -/
noncomputable section
namespace T22.Split.Layers.Contractible
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem same_fiber (he : fold u v i = fold u v j) :
    i = j ∨ G i j = true :=
  if hi : i = v then
    if hj : j = v then Or.inl (hi.trans hj.symm)
    else
      have h1 : u = j := by simpa [fold,hi,hj] using he
      Or.inr (by rw [hi,← h1,h.sym]; exact h.edge)
  else if hj : j = v then
    have h1 : i = u := by simpa [fold,hi,hj] using he
    Or.inr (by rw [hj,h1]; exact h.edge)
  else Or.inl (by simpa [fold,hi,hj] using he)

def core (G : AdjTable) (u v : Vertex) (S : Finset Vertex) :=
  (support G).filter fun i => fold u v i ∉ S

theorem core_conn (hc : Linked (merge G u v) (support (merge G u v) \ S)) :
    Linked G (core G u v S) :=
  fun P cl x hx px y hy =>
    let R := fun i => ∀ j ∈ core G u v S, fold u v j = i → P j
    have here : R (fold u v x) :=
      fun j hj he => (h.same_fiber he.symm).elim (fun e => e ▸ px)
        (fun e => cl _ _ hx hj e px)
    have inside : ∀ i ∈ core G u v S, fold u v i ∈ support (merge G u v) \ S :=
      fun _ h₁ => mem_sdiff.mpr
        ⟨h.subset_fold (mem_filter.mp h₁).1, (mem_filter.mp h₁).2⟩
    have hcR : ClosedOn (merge G u v) (support (merge G u v) \ S) R :=
      fun i j hi hj ij hiR k hk he =>
        let ⟨x,y,e,hx,hy⟩ := h.pull_edge ij
        have hx' : x ∈ core G u v S :=
          mem_filter.mpr ⟨mem_support.mpr ⟨_,e⟩,hx.symm ▸ (mem_sdiff.mp hi).2⟩
        have hy' : y ∈ core G u v S :=
          mem_filter.mpr ⟨mem_support.mpr ⟨_,(h.sym _ _).trans e⟩,hy.symm ▸ (mem_sdiff.mp hj).2⟩
        have py := cl _ _ hx' hy' e (hiR _ hx' hx)
        (h.same_fiber (hy.trans he.symm)).elim (fun eq => eq ▸ py)
          (fun ey => cl _ _ hy' hk ey py)
    hc _ hcR _ (inside _ hx) here _ (inside _ hy) _ hy rfl

theorem extend_core (hc : Linked (merge G u v) (support (merge G u v) \ S))
    (hr : ∀ i ∈ T, fold u v i ∈ S)
    (near : ∀ i ∈ support G \ T, ∃ j ∈ core G u v S, i = j ∨ G i j = true) :
    Linked G (support G \ T) :=
  fun P cl x hx px y hy =>
    have sub : core G u v S ⊆ support G \ T :=
      fun i hi => mem_sdiff.mpr ⟨(mem_filter.mp hi).1, fun he => (mem_filter.mp hi).2 (hr i he)⟩
    let ⟨i,hi,hxi⟩ := near x hx
    let ⟨j,hj,hyj⟩ := near y hy
    have pi := hxi.elim (fun e => e ▸ px) (fun e => cl _ _ hx (sub hi) e px)
    have pj := h.core_conn hc P (fun _ _ f g => cl _ _ (sub f) (sub g)) _ hi pi _ hj
    hyj.elim (fun e => e.symm ▸ pj) (fun e => cl _ _ (sub hj) hy ((h.sym _ _).trans e) pj)

end T22.Split.Layers.Contractible

end


/-! A pivot left off the lifted cycle must have a neighbor outside.
There are at least four neighbors, and the cycle uses at most two
external neighbors plus the other endpoint of the contracted edge. -/
namespace T22.Split.Layers.Contractible
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem v_notin (hs : RingSet (merge G u v) S) : v ∉ S :=
  fun hv =>
    let ⟨w, hw⟩ := card_pos.mp ((by decide : 0 < 2).trans_eq (hs.2.1 v hv).symm)
    merged_deleted (H := G) (u := u) (v := v)
      (mem_support.mpr ⟨w,hood_mem.mp (mem_inter.mp hw).1⟩)

theorem outside_neighbor (m : Mesh G) (hs : RingSet (merge G u v) S)
    (he : i = u ∨ i = v) (hi : i ∈ support G) (hu : u ∈ S) :
    ∃ j ∈ core G u v S, G i j = true :=
  let K := hood (merge G u v) u ∩ S
  let t := (if i = u then v else u)
  have size : (insert t K).card < (hood G i).card :=
    (card_insert_le _ _).trans_lt (by
      have hh : K.card = 2 := hs.2.1 _ hu
      have := m.min i hi
      omega)
  let ⟨j,hj,hk⟩ := exists_mem_notMem_of_card_lt_card size
  have ij := hood_mem.mp hj
  have hv : j ≠ v ∧ j ≠ u := by
    have jt : j ≠ t := fun e => hk (mem_insert.mpr (Or.inl e))
    have ji : j ≠ i := (m.distinct ij).symm
    exact he.elim (fun e => ⟨by simpa only [t,if_pos e] using jt, e ▸ ji⟩)
      (fun e => ⟨e ▸ ji, by simpa only [t, if_neg (show i ≠ u from e ▸ h.distinct.symm)] using jt⟩)
  have jp : merge G u v u j = true :=
    h.merged_neighbor.mpr ⟨hv.2,hv.1,he.elim (fun e => Or.inl (e ▸ ij)) (fun e => Or.inr (e ▸ ij))⟩
  have joff : fold u v j ∉ S :=
    fun e => hk (mem_insert.mpr (Or.inr (mem_inter.mpr
      ⟨hood_mem.mpr jp, by simpa only [fold, if_neg hv.1] using e⟩)))
  ⟨j,mem_filter.mpr ⟨mem_support.mpr ⟨_,m.rev ij⟩, joff⟩,ij⟩

theorem transfer (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (ht : RingSet G T) (image : ∀ i ∈ T, fold u v i ∈ S)
    (rest : ∀ i ∈ S, i ≠ u → i ∈ T) :
    ¬ Linked (merge G u v) (support (merge G u v) \ S) :=
  fun hc => sep T ht (h.extend_core hc image (fun i hi =>
    if hf : fold u v i ∈ S then
      have hu : fold u v i = u := Classical.byContradiction fun hne =>
        have hiv : i ≠ v := fun e => hne (by simp [fold,e])
        (mem_sdiff.mp hi).2 (by simpa only [fold, if_neg hiv] using rest _ hf hne)
      have he : i = u ∨ i = v :=
        if e : i = v then Or.inr e else Or.inl (by simpa only [fold,if_neg e] using hu)
      let ⟨j,hj,ij⟩ := h.outside_neighbor m hs he (mem_sdiff.mp hi).1 (hu ▸ hf)
      ⟨j,hj,Or.inr ij⟩
    else ⟨i,mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hf⟩, Or.inl rfl⟩))

end T22.Split.Layers.Contractible


/-! Transport of the cycle if at most one of the identified endpoints
is needed in the preimage. -/
namespace T22.Split.Layers
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
variable {G H : AdjTable} {u v a b i j : Vertex} {S T : Finset Vertex}

theorem RingSet.rename (hs : RingSet H S) (σ : Equiv.Perm Vertex)
    (he : ∀ i ∈ S, ∀ j ∈ S, G (σ i) (σ j) = H i j) : RingSet G (S.image σ) := by
  refine ⟨hs.1.image _, ?_, ?_⟩
  · exact fun y hy =>
      let ⟨i,hi,e⟩ := mem_image.mp hy
      have hi' : (hood G (σ i) ∩ S.image σ).card = 2 := by
        rw [hood_card, sum_image σ.injective.injOn]
        exact (sum_congr rfl (fun j hj => congrArg Bool.toNat (he i hi j hj))).trans
          ((hood_card H i S).symm.trans (hs.2.1 i hi))
      e ▸ hi'
  · intro i hi j hj k hk
    exact
      let ⟨x,hx,ex⟩ := mem_image.mp hi
      let ⟨y,hy,ey⟩ := mem_image.mp hj
      let ⟨z,hz,ez⟩ := mem_image.mp hk
      by rw [← ex,← ey,← ez,he _ hx _ hy,he _ hy _ hz,he _ hz _ hx]; exact hs.2.2 x hx y hy z hz

namespace Contractible
variable (h : Contractible G u v a b)
include h

theorem thin (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (σ : Equiv.Perm Vertex) (he : σ u = u ∨ σ u = v)
    (fixed : ∀ i ∈ S, i ≠ u → σ i = i)
    (sel : u ∈ S → ∀ y ∈ S, y ≠ u → merge G u v u y = true → G (σ u) y = true) :
    ¬ Linked (merge G u v) (support (merge G u v) \ S) :=
  have nv := h.v_notin hs
  have nonv : ∀ y ∈ S, y ≠ v := fun _ hy e => nv (e ▸ hy)
  have keep (hu : u ∈ S) (y) (hy : y ∈ S) :
      G (σ u) (σ y) = merge G u v u y := by
    by_cases e : y = u
    · simp only [e, h.loop, merge, or_true, if_true]
    · rw [fixed y hy e]
      exact Bool.eq_iff_iff.mpr
        ⟨fun hσ => h.merged_neighbor.mpr ⟨e,nonv y hy,
          he.elim (fun k => Or.inl (k ▸ hσ)) (fun k => Or.inr (k ▸ hσ))⟩,sel hu y hy e⟩
  have e (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      G (σ i) (σ j) = merge G u v i j :=
    if ei : i = u then by subst i; exact keep hi _ hj
    else if ej : j = u then by subst j; rw [h.sym,h.merged_sym]; exact keep hj _ hi
    else by rw [fixed _ hi ei, fixed _ hj ej, h.merge_off ei (nonv _ hi) ej (nonv _ hj)]
  have img : ∀ i ∈ S.image σ, fold u v i ∈ S := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact if xu : x = u then
      have hu : u ∈ S := xu ▸ hx
      he.elim (fun es => by simp only [xu,es,fold,if_neg h.distinct,hu])
        (fun es => by simp [xu,es,fold,hu])
    else by simpa only [fixed x hx xu, fold,if_neg (nonv x hx)] using hx
  have rest : ∀ i ∈ S, i ≠ u → i ∈ S.image σ :=
    fun i hi hu => mem_image.mpr ⟨i,hi,fixed i hi hu⟩
  h.transfer m sep hs (hs.rename σ e) img rest

end Contractible
end T22.Split.Layers


/-! A cycle with exclusive neighbors on opposite sides of the merged
vertex expands to a cycle containing both endpoints of the contracted
edge. Its new vertex is adjacent in the cycle only to the retained endpoint
and its own exclusive neighbor. -/
namespace T22.Split.Layers.Contractible
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
variable {G : AdjTable} {u v a b i j x y : Vertex} {S : Finset Vertex}
variable (h : Contractible G u v a b)
include h

theorem thick_free (m : Mesh G) (hs : RingSet (merge G u v) S)
    (hn : hood G v ∩ insert v S = {u,y}) (hy : G u y = false) :
    TriFree G (insert v S) :=
  have nv := h.v_notin hs
  have off (i) (hi : i ∈ S) : i ≠ v := fun e => nv (e ▸ hi)
  have lift {i j} (hi : i ∈ S) (hj : j ∈ S) (ij : G i j = true) : merge G u v i j = true :=
    (h.lift_edge ij).elim (fun e => (m.distinct ij
      (by simpa only [fold,if_neg (off i hi),if_neg (off j hj)] using e)).elim)
      (fun e => by simpa only [fold,if_neg (off i hi),if_neg (off j hj)] using e)
  have via {i j} (hi : i ∈ insert v S) (hj : j ∈ insert v S)
      (vi : G v i = true) (ij : G i j = true) (jv : G j v = true) : False :=
    have hi' : i = u ∨ i = y := by
      simpa only [hn,mem_insert,mem_singleton] using
        (mem_inter.mpr ⟨hood_mem.mpr vi,hi⟩ : i ∈ hood G v ∩ insert v S)
    have hj' : j = u ∨ j = y := by
      simpa only [hn,mem_insert,mem_singleton] using
        (mem_inter.mpr ⟨hood_mem.mpr (m.rev jv),hj⟩ : j ∈ hood G v ∩ insert v S)
    by
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
      all_goals first | exact m.distinct ij rfl | exact Bool.false_ne_true (hy.symm.trans ij) |
        exact Bool.false_ne_true (hy.symm.trans (m.rev ij))
  fun i hi j hj k hk ij jk => Bool.eq_false_iff.mpr fun ki =>
    (mem_insert.mp hi).elim (fun iv => via hj hk (iv ▸ ij) jk (iv ▸ ki)) fun iS =>
    (mem_insert.mp hj).elim (fun jv => via hk hi (jv ▸ jk) ki (jv ▸ ij)) fun jS =>
    (mem_insert.mp hk).elim (fun kv => via hi hj (kv ▸ ki) ij (kv ▸ jk)) fun kS =>
      Bool.false_ne_true ((hs.2.2 i iS j jS k kS (lift iS jS ij) (lift jS kS jk)).symm.trans
        (lift kS iS ki))

theorem other_count (m : Mesh G) (hs : RingSet (merge G u v) S)
    (hu : u ∈ S) (apart : ∀ i ∈ S, i ≠ u → G u i = true → G v i = true → False)
    (hi : i ∈ S) (iu : i ≠ u) : (hood G i ∩ insert v S).card = 2 :=
  have nv := h.v_notin hs
  have iv : i ≠ v := fun e => nv (e ▸ hi)
  have both : (G i u).toNat + (G i v).toNat = (merge G u v i u).toNat := by
    have bad : G i u = true → G i v = true → False := fun hu hv => apart i hi iu (m.rev hu) (m.rev hv)
    simp only [merge,iv,iu,h.distinct,or_self,if_false,if_true]
    cases hx : G i u <;> cases hy : G i v <;> first | rfl | exact (bad hx hy).elim
  have inside : ∑ j ∈ S.erase u, (G i j).toNat = ∑ j ∈ S.erase u, (merge G u v i j).toNat :=
    sum_congr rfl (fun j hj => congrArg Bool.toNat
      (h.merge_off iu iv (mem_erase.mp hj).1 (fun e => nv (e ▸ (mem_erase.mp hj).2))).symm)
  by
    rw [hood_card, sum_insert nv, ← hs.2.1 i hi, hood_card]
    rw [← add_sum_erase S (fun j => (G i j).toNat) hu,
        ← add_sum_erase S (fun j => (merge G u v i j).toNat) hu, inside, ← both]
    omega



theorem thick (m : Mesh G) (sep : Separates G) (hs : RingSet (merge G u v) S)
    (hu : u ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (yu : y ≠ u) (gx : merge G u v u x = true)
    (gy : merge G u v u y = true) (vx : G v x = false) (uy : G u y = false) :
    ¬Linked (merge G u v) (support (merge G u v) \ S) :=
  have nv := h.v_notin hs
  have ux := (h.merged_neighbor.mp gx).2.2.resolve_right (by simp [vx])
  have vy := (h.merged_neighbor.mp gy).2.2.resolve_left (by simp [uy])
  have xy : x ≠ y := fun e => Bool.false_ne_true (uy.symm.trans (e ▸ ux))
  have two : hood (merge G u v) u ∩ S = {x,y} :=
    pair_of_card (hs.2.1 u hu) (mem_inter.mpr ⟨hood_mem.mpr gx,hx⟩)
      (mem_inter.mpr ⟨hood_mem.mpr gy,hy⟩) xy
  have outer (i) (hi : i ∈ S) (n : i ≠ u) (he : G u i = true ∨ G v i = true) :
      i = x ∨ i = y :=
    have e : i ∈ hood (merge G u v) u ∩ S := mem_inter.mpr ⟨hood_mem.mpr
      (h.merged_neighbor.mpr ⟨n,fun e => nv (e ▸ hi),he⟩),hi⟩
    by simpa only [two,mem_insert,mem_singleton] using e
  have first (i) (hi : i ∈ S) (e : G u i = true) : i = x :=
    (outer _ hi (m.distinct e).symm (.inl e)).resolve_right
      (fun eq => Bool.false_ne_true (uy.symm.trans (eq ▸ e)))
  have second (i) (hi : i ∈ S) (n : i ≠ u) (e : G v i = true) : i = y :=
    (outer _ hi n (.inr e)).resolve_left (fun eq => Bool.false_ne_true (vx.symm.trans (eq ▸ e)))
  have third (i) (hi : i ∈ S) (n : i ≠ u) (ui : G u i = true) (vi : G v i = true) : False :=
    xy ((first i hi ui).symm.trans (second i hi n vi))
  have cu : hood G u ∩ insert v S = {v,x} :=
    ext fun i => by
      simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      exact ⟨fun h₁ => h₁.2.imp_right (fun hi => first i hi h₁.1),
        fun h₁ => h₁.elim (fun e => ⟨e.symm ▸ h.edge, Or.inl e⟩)
          (fun e => ⟨e.symm ▸ ux, Or.inr (e.symm ▸ hx)⟩)⟩
  have cv : hood G v ∩ insert v S = {u,y} :=
    ext fun i => by
      simp only [mem_inter, hood_mem, mem_insert, mem_singleton]
      exact ⟨fun h₁ => or_iff_not_imp_left.mpr fun e =>
        second i (h₁.2.resolve_left (m.distinct h₁.1).symm) e h₁.1,
        fun h₁ => h₁.elim (fun e => ⟨e.symm ▸ m.rev h.edge, Or.inr (e.symm ▸ hu)⟩)
          (fun e => ⟨e.symm ▸ vy, Or.inr (e.symm ▸ hy)⟩)⟩
  have ht : RingSet G (insert v S) :=
    ⟨insert_nonempty _ _, fun i hi =>
      if ei : i = u then by simp [ei,cu,(h.merged_neighbor.mp gx).2.1.symm]
      else (mem_insert.mp hi).elim (fun e => by simp [e,cv,yu.symm])
        (fun e => h.other_count m hs hu third e ei),
      h.thick_free m hs cv uy⟩
  h.transfer m sep hs ht (fun i hi =>
    (mem_insert.mp hi).elim (fun e => by simp [fold,e,hu])
      (fun hc => by simp [fold,show i ≠ v from fun e => nv (e ▸ hc),hc]))
    (fun _ hi _ => mem_insert_of_mem hi)


theorem merge_separates (m : Mesh G) (sep : Separates G) :
    Separates (merge G u v) :=
  fun S hs =>
    if hu : u ∈ S then
      if left : ∀ y ∈ S, y ≠ u → merge G u v u y = true → G u y = true then
        h.thin m sep hs (Equiv.refl _) (Or.inl rfl) (fun _ _ _ => rfl) (fun _ => left)
      else if right : ∀ x ∈ S, x ≠ u → merge G u v u x = true → G v x = true then
        h.thin m sep hs (Equiv.swap u v) (.inr (Equiv.swap_apply_left _ _))
          (fun i hi iu => Equiv.swap_apply_of_ne_of_ne iu (fun e => h.v_notin hs (e ▸ hi)))
          (by simpa only [Equiv.swap_apply_left] using fun _ : u ∈ S => right)
      else by
        push Not at left right
        exact
          let ⟨x,hx,_,gx,xv⟩ := right
          let ⟨y,hy,yu,gy,uy⟩ := left
          h.thick m sep hs hu hx hy yu gx gy (Bool.eq_false_iff.mpr xv) (Bool.eq_false_iff.mpr uy)
    else h.thin m sep hs (Equiv.refl _) (Or.inl rfl) (fun _ _ _ => rfl)
      (fun h₁ => (hu h₁).elim)

end T22.Split.Layers.Contractible


/-! Base of the split induction. A six-vertex graph with the given
degree sum is the complete graph minus a perfect matching. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace Base
variable {G : AdjTable}

def miss (G : AdjTable) (x : Vertex) := support G \ hood G x

structure Six (G : AdjTable) : Prop where
  graph : Mesh G
  size : (support G).card = 6
  deg : ∀ x ∈ support G, (hood G x).card = 4

theorem six_of_sum (m : Mesh G) (n : (support G).card = 6)
    (w : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) : Six G :=
  have h : (∑ _ ∈ support G, (4:ℕ)) = ∑ i ∈ support G, (hood G i).card := by
    rw [sum_const, smul_eq_mul]
    omega
  ⟨m, n, fun i hi => ((sum_eq_sum_iff_of_le m.min).mp h i hi).symm⟩

variable (m : Six G) {x y z : Vertex}
include m

theorem misses (hx : x ∈ support G) : (miss G x).card = 2 :=
  have hs : hood G x ⊆ support G :=
    fun _ hj => mem_support.mpr ⟨_,(m.graph.sym _ _).trans (hood_mem.mp hj)⟩
  by rw [miss,card_sdiff_of_subset hs,m.size,m.deg x hx]

theorem self_mem (hx : x ∈ support G) : x ∈ miss G x :=
  mem_sdiff.mpr ⟨hx, fun e => Bool.false_ne_true ((m.graph.loop _).symm.trans (hood_mem.mp e))⟩

theorem same (hx : x ∈ support G) (hy : y ∈ miss G x) : miss G y = miss G x :=
  have hs := (mem_sdiff.mp hy).1
  if e : x = y then by rw [e]
  else
    have f : x ∈ miss G y :=
      mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp hy).2
        (hood_mem.mpr ((m.graph.sym _ _).trans (hood_mem.mp h)))⟩
    have eq : ∀ S : Finset Vertex, S.card = 2 → x ∈ S → y ∈ S → S = {x,y} :=
      fun _ h hx hy => (eq_of_subset_of_card_le
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [h,e])).symm
    (eq _ (misses m hs) f (self_mem m hs)).trans
      (eq _ (misses m hx) (self_mem m hx) hy).symm

theorem disjoint_of_distinct (hx : x ∈ support G) (hy : y ∈ support G)
    (hn : y ∉ miss G x) : Disjoint (miss G x) (miss G y) :=
  Finset.disjoint_left.mpr fun _ ha hb => hn
    (((same m hy hb).symm.trans (same m hx ha)) ▸ self_mem m hy)

theorem centers : ∃ p : Fin 3 → Vertex, (∀ i, p i ∈ support G) ∧
    ∀ i j, i ≠ j → Disjoint (miss G (p i)) (miss G (p j)) :=
  let ⟨x,hx⟩ := card_pos.mp (show 0 < (support G).card by rw [m.size]; decide)
  let ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card
    (show (miss G x).card < (support G).card by rw [misses m hx,m.size];decide)
  have hxy := disjoint_of_distinct m hx hy hny
  have h : (miss G x ∪ miss G y).card < (support G).card := by
    rw [card_union_of_disjoint hxy,misses m hx,misses m hy,m.size]
    decide
  let ⟨z,hz,hnz⟩ := exists_mem_notMem_of_card_lt_card h
  have hxz := disjoint_of_distinct m hx hz (fun e => hnz (mem_union_left _ e))
  have hyz := disjoint_of_distinct m hy hz (fun e => hnz (mem_union_right _ e))
  ⟨![x,y,z], by intro i; fin_cases i <;> assumption, by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hxy,hxy.symm,hxz,hxz.symm,hyz,hyz.symm]⟩


def active (p : Fin 3 × Bool) : Vertex := ⟨2*p.1.val + p.2.toNat,
  by have := p.1.isLt; cases p.2 <;> simp <;> omega⟩

omit m in
theorem inj_active : Function.Injective active :=
  show ∀ ⦃a b⦄, active a = active b → a = b by decide

omit m in
theorem active_lt (i : Fin 3 × Bool) : (active i).val < 6 :=
  (show ∀ j, (active j).val < 6 by decide) i

omit m in
theorem active_pairs (i j : Fin 3 × Bool) :
    octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 :=
  (show ∀ i j, octahedral (active i) (active j) = true ↔ i.1 ≠ j.1 by decide) i j

theorem index_pair : ∃ f : Fin 3 × Bool → Vertex,
    Function.Injective f ∧ (∀ i, f i ∈ support G) ∧
    ∀ i j, G (f i) (f j) = true ↔ i.1 ≠ j.1 :=
  let ⟨p,hp,dis⟩ := centers m
  have choose : ∀ i, ∃ g : Bool → Vertex, Function.Injective g ∧ ∀ j, g j ∈ miss G (p i) :=
    fun i =>
      let ⟨x,y,ne,e⟩ := card_eq_two.mp (misses m (hp i))
      ⟨fun j => if j then x else y,
        fun a b => by cases a <;> cases b <;> simp [ne,ne.symm],
        fun j => by cases j <;> simp [e]⟩
  let f := fun a : Fin 3 × Bool => (choose a.1).choose a.2
  have hit (a : Fin 3 × Bool) : f a ∈ miss G (p a.1) := (choose a.1).choose_spec.2 a.2
  have fs (a) : f a ∈ support G := (mem_sdiff.mp (hit a)).1
  have eq (a b : Fin 3 × Bool) (e : f a = f b) : a.1 = b.1 :=
    Classical.byContradiction fun n =>
      (disjoint_left.mp (dis _ _ n)) (hit a) (e.symm ▸ hit b)
  have inj : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    have hi : i = j := eq _ _ e
    subst j
    exact congrArg (Prod.mk i) ((choose i).choose_spec.1 e)
  have iff (a b : Fin 3 × Bool) : f b ∈ miss G (f a) ↔ a.1 = b.1 :=
    (show f b ∈ miss G (f a) ↔ f b ∈ miss G (p a.1) by rw [same m (hp _) (hit a)]).trans
      ⟨fun h => Classical.byContradiction fun n => disjoint_left.mp (dis _ _ n) h (hit b),
       fun h => by rw [h]; exact hit b⟩
  ⟨f, inj, fs, fun a b => by
    simp only [miss, mem_sdiff, fs, true_and, hood_mem] at iff
    exact (not_not.symm.trans (not_congr (iff a b)))⟩


theorem identify : Same octahedral G :=
  let ⟨g,hg,hs,adj⟩ := index_pair m
  let ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair active g inj_active hg
  have im : univ.image g = support G :=
    eq_of_subset_of_card_le (fun _ hi => by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact hs j)
      (by rw [m.size,card_image_of_injective _ hg,card_univ];decide)
  have from_active (i : Vertex) (h : σ i ∈ support G) : ∃ j, active j = i :=
    let ⟨j,_,hj⟩ := mem_image.mp (show σ i ∈ univ.image g by rwa [im])
    ⟨j,σ.injective ((hσ j).trans hj)⟩
  have from_index (i : Vertex) (hi : i.val < 6) : ∃ j, active j = i :=
    (show ∀ k : Vertex, k.val < 6 → ∃ j, active j = k by decide) i hi
  have e (i j) : octahedral i j = G (σ i) (σ j) := by
    apply Bool.eq_iff_iff.mpr
    exact
      have both (ex : ∃ a, active a = i) (ey : ∃ b, active b = j) :
          octahedral i j = true ↔ G (σ i) (σ j) = true :=
        let ⟨a,ea⟩ := ex
        let ⟨b,eb⟩ := ey
        by rw [← ea, ← eb, hσ, hσ, active_pairs, adj]
      ⟨fun h =>
          have hv := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
          (both (from_index _ (Nat.blt_eq.mp hv.1)) (from_index _ (Nat.blt_eq.mp hv.2))).mp h,
        fun h => (both (from_active _ (mem_support.mpr ⟨_, h⟩))
          (from_active _ (mem_support.mpr ⟨_, (m.graph.sym _ _).trans h⟩))).mpr h⟩
  ⟨σ,e⟩

end Base
end T22.Split.Layers

end
