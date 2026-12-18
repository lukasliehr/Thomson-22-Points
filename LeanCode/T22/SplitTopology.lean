import T22.SplitGraph

/-! Adapted to 22 labels from the server proofs in Thomson17-Verify, modules MapMesh MapParity MapOrbit MapWinding. -/


/-! Conditions on a pure graph that are used in finding the next
    contractible edge.  The vertex set is the support inside Fin 22. -/

noncomputable section
open T22.Rank.Labels (Vertex)
open T22.Drawing Finset
open scoped Classical
namespace T22.Split.Layers

def hood (G : AdjTable) (i : Vertex) : Finset Vertex := univ.filter fun j => G i j = true
@[simp] theorem hood_mem {G : AdjTable} {i j} : j ∈ hood G i ↔ G i j = true := by simp [hood]

def ClosedOn (G : AdjTable) (s : Finset Vertex) (P : Vertex → Prop) : Prop :=
  ∀ x y, x ∈ s → y ∈ s → G x y = true → P x → P y

def Linked (G : AdjTable) (s : Finset Vertex) : Prop :=
  ∀ P, ClosedOn G s P → ∀ x ∈ s, P x → ∀ y ∈ s, P y

def RingSet (G : AdjTable) (s : Finset Vertex) : Prop :=
  s.Nonempty ∧ (∀ i ∈ s, (hood G i ∩ s).card = 2) ∧
    ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, G i j = true → G j k = true → G k i = false

def Separates (G : AdjTable) : Prop :=
  ∀ s, RingSet G s → ¬Linked G (support G \ s)

structure Mesh (G : AdjTable) : Prop where
  sym : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = false
  min : ∀ i ∈ support G, 4 ≤ (hood G i).card
  adj : ∀ i j, G i j = true → (hood G i ∩ hood G j).card = 2
  link : ∀ i, Linked G (hood G i)

@[simp] theorem relation_hood (T : Atlas) (i) : hood (relation T) i = T.nbr i := by
  ext j; simp [relation]

@[simp] theorem relation_edge {T : Atlas} {i j} : relation T i j = true ↔ T.edge i j :=
  decide_eq_true_iff

theorem relation_support {T : Atlas} (h : T.Regular) : support (relation T) = univ := by
  refine eq_univ_of_forall (fun i => mem_support.mpr ?_)
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (h.degree i))
  exact ⟨j,relation_edge.mpr (Atlas.mem_nbr.mp hj)⟩

theorem full_common {T : Atlas} (h : T.Regular) (hp : T.Pure) {i j}
    (e : T.edge i j) : (T.nbr i ∩ T.nbr j).card = 2 := by
  obtain ⟨a,ta⟩ := hp _ _ e
  obtain ⟨b,tb⟩ := hp _ _ (h.rev e)
  have ne : a ≠ b := by
    intro f
    subst b
    exact ta.a.not_rev h tb.c
  have eq : T.nbr i ∩ T.nbr j = {a,b} := by
    ext k
    rw [mem_inter,Atlas.mem_nbr,Atlas.mem_nbr,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hk,hl⟩
      rcases h.clique i j k e hl (h.rev hk) with t|t
      · exact Or.inl (t.a.next.symm.trans ta.a.next)
      · exact Or.inr (t.b.next.symm.trans tb.a.next)
    · rintro (rfl|rfl)
      · exact ⟨h.rev ta.c.edge,ta.b.edge⟩
      · exact ⟨tb.b.edge,h.rev tb.c.edge⟩
  simp [eq,ne]

theorem relation_mesh {T : Atlas} (h : T.Regular) (hp : T.Pure) : Mesh (relation T) := by
  refine ⟨fun i j => ?_,fun i => ?_,fun i _ => ?_,fun i j e => ?_,fun i => ?_⟩
  · exact Bool.eq_iff_iff.mpr (by simp only [relation_edge]; exact ⟨h.rev,h.rev⟩)
  · exact Bool.eq_false_iff.mpr fun e => h.ne (relation_edge.mp e) rfl
  · rw [relation_hood];exact h.degree i
  · rw [relation_hood,relation_hood];exact full_common h hp (relation_edge.mp e)
  · rw [relation_hood]
    intro P f x hx px y hy
    refine h.cycle i P ?_ x (h.rev (Atlas.mem_nbr.mp hx)) px y (h.rev (Atlas.mem_nbr.mp hy))
    intro a e pa
    obtain ⟨b,t⟩ := hp _ _ e
    rw [t.a.next]
    exact f a b (Atlas.mem_nbr.mpr (h.rev e)) (Atlas.mem_nbr.mpr t.b.edge)
      (relation_edge.mpr (h.rev t.c.edge)) pa

end T22.Split.Layers

end


/-! Removing one point from a connected, 2-regular link leaves a
    connected path.  The parity count avoids constructing a new cycle. -/
noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers
variable {G : AdjTable} {S K : Finset Vertex} {u v : Vertex}

theorem Linked.cross (hc : Linked G S) (sub : K ⊆ S) (h : K.Nonempty)
    (out : (S \ K).Nonempty) : ∃ i ∈ K, ∃ j ∈ S \ K, G i j = true := by
  by_contra hn
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := out
  have t : ClosedOn G S (· ∈ K) := by
    intro i j _ hy hxy hi
    exact Classical.byContradiction fun hj => hn ⟨i,hi,j,mem_sdiff.mpr ⟨hy,hj⟩,hxy⟩
  exact (mem_sdiff.mp hy).2 (hc _ t _ (sub hx) hx _ (mem_sdiff.mp hy).1)

theorem hood_card (G : AdjTable) (x : Vertex) (S : Finset Vertex) :
    (hood G x ∩ S).card = ∑ i ∈ S, (G x i).toNat := by
  have eq (i) : (G x i).toNat = if G x i = true then 1 else 0 := by cases G x i <;> rfl
  simp_rw [eq]
  rw [sum_boole,Nat.cast_id]
  exact congrArg card (by ext j; simp [and_comm])

namespace Mesh
variable (m : Mesh G)
include m

theorem degree_even (S : Finset Vertex) : ∃ k, ∑ i ∈ S, (hood G i ∩ S).card = k + k := by
  let w := fun i j => if i < j then (G i j).toNat else 0
  have e (i j) : (G i j).toNat = w i j + w j i := by
    rcases lt_trichotomy i j with h|h|h
    · simp [w,h,not_lt.mpr h.le]
    · simp [h,w,m.loop]
    · simp [w,h,not_lt.mpr h.le,m.sym i j]
  refine ⟨∑ i ∈ S,∑ j ∈ S,w i j,?_⟩
  simp_rw [hood_card,e,sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem link_reg {i} (hi : i ∈ hood G u) :
    (hood G i ∩ hood G u).card = 2 :=
  m.adj _ _ ((m.sym _ _).trans (hood_mem.mp hi))

theorem touch (hc : Linked G S) (hv : v ∈ S) (sub : K ⊆ S.erase v)
    (hne : K.Nonempty) (closed : ClosedOn G (S.erase v) (· ∈ K)) :
    ∃ x ∈ K, G v x = true := by
  have ne : v ∉ K := fun z => notMem_erase _ _ (sub z)
  obtain ⟨i,hi,j,hj,e⟩ := hc.cross (sub.trans (erase_subset _ _)) hne
    ⟨v,mem_sdiff.mpr ⟨hv,ne⟩⟩
  have eq : j = v := Classical.byContradiction fun h => (mem_sdiff.mp hj).2
    (closed _ _ (sub hi) (mem_erase.mpr ⟨h,(mem_sdiff.mp hj).1⟩) e hi)
  exact ⟨i,hi,(m.sym v i).trans (eq ▸ e)⟩

theorem erase_linked (hc : Linked G S)
    (hd : ∀ i ∈ S, (hood G i ∩ S).card = 2) (hv : v ∈ S) :
    Linked G (S.erase v) := by
  intro P hp i hi pi j hj
  by_contra pj
  let X := (S.erase v).filter P
  let Y := (S.erase v).filter fun z => ¬P z
  have Xs : X ⊆ S.erase v := filter_subset _ _
  have Ys : Y ⊆ S.erase v := filter_subset _ _
  have cx : ClosedOn G (S.erase v) (· ∈ X) :=
    fun a b ha hb ab hx => mem_filter.mpr ⟨hb,hp _ _ ha hb ab (mem_filter.mp hx).2⟩
  have cy : ClosedOn G (S.erase v) (· ∈ Y) :=
    fun a b ha hb ab hy => mem_filter.mpr ⟨hb,fun h => (mem_filter.mp hy).2
      (hp _ _ hb ha ((m.sym _ _).trans ab) h)⟩
  obtain ⟨x,hx,ex⟩ := m.touch hc hv Xs ⟨i,mem_filter.mpr ⟨hi,pi⟩⟩ cx
  obtain ⟨y,hy,ey⟩ := m.touch hc hv Ys ⟨j,mem_filter.mpr ⟨hj,pj⟩⟩ cy
  have xy : x ≠ y := fun e => (mem_filter.mp hy).2 (e ▸ (mem_filter.mp hx).2)
  have eq : ({x,y} : Finset Vertex) = hood G v ∩ S := by
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_insert.mp hz with e|e
      · rw [e];exact mem_inter.mpr ⟨hood_mem.mpr ex,(mem_erase.mp (Xs hx)).2⟩
      · rw [mem_singleton.mp e];exact mem_inter.mpr ⟨hood_mem.mpr ey,(mem_erase.mp (Ys hy)).2⟩
    · simp [hd v hv,xy]
  have xv : v ∉ X := fun t => notMem_erase _ _ (Xs t)
  have cnt (z) (hz : z ∈ X) : (hood G z ∩ X).card + (if z = x then 1 else 0) = 2 := by
    have zz := (mem_erase.mp (Xs hz)).2
    have sub : hood G z ∩ X ⊆ hood G z ∩ S :=
      inter_subset_inter (Subset.refl _) (Xs.trans (erase_subset _ _))
    have out {k} (hk : k ∈ hood G z ∩ S) (kn : k ≠ v) : k ∈ hood G z ∩ X :=
      let ⟨kz,ks⟩ := mem_inter.mp hk
      mem_inter.mpr ⟨kz,cx z k (Xs hz) (mem_erase.mpr ⟨kn,ks⟩) (hood_mem.mp kz) hz⟩
    split_ifs with e
    · have vz : v ∈ hood G z := hood_mem.mpr ((m.sym _ _).trans (e.symm ▸ ex))
      have he : insert v (hood G z ∩ X) = hood G z ∩ S := Subset.antisymm
        (insert_subset (mem_inter.mpr ⟨vz,hv⟩) sub)
        (fun k hk => mem_insert.mpr (or_iff_not_imp_left.mpr (out hk)))
      rw [← card_insert_of_notMem (show v ∉ hood G z ∩ X from fun t => xv (mem_inter.mp t).2),
          he,hd _ zz]
    · have vz : v ∉ hood G z := by
        intro vz
        have hz' : z ∈ ({x,y} : Finset Vertex) := eq.symm ▸ mem_inter.mpr
          ⟨hood_mem.mpr ((m.sym _ _).trans (hood_mem.mp vz)),zz⟩
        have zy := mem_singleton.mp ((mem_insert.mp hz').resolve_left e)
        exact (mem_filter.mp hy).2 (zy ▸ (mem_filter.mp hz).2)
      have he : hood G z ∩ X = hood G z ∩ S := Subset.antisymm sub
        (fun k hk => out hk (fun e => vz (e ▸ (mem_inter.mp hk).1)))
      rw [he,hd _ zz,add_zero]
  obtain ⟨k,hk⟩ := m.degree_even X
  have hsum := sum_congr (s₁ := X) rfl cnt
  rw [sum_add_distrib,hk,sum_ite_eq',if_pos hx,sum_const,nsmul_eq_mul] at hsum
  omega

end Mesh
end T22.Split.Layers

end


/-! Nonbacktracking orbits inside a two-regular induced subgraph. -/

noncomputable section
open T22.Rank.Labels (Vertex)
open Finset
open scoped Classical
namespace T22.Split.Layers

variable {G : AdjTable} {s : Finset Vertex}

abbrev Dir (G : AdjTable) (s : Finset Vertex) :=
  {d : Vertex × Vertex // d.1 ∈ s ∧ d.2 ∈ s ∧ G d.1 d.2 = true}

namespace Mesh
variable (m : Mesh G)
include m

theorem distinct {x y : Vertex} (xy : G x y = true) : x ≠ y := by
  intro e
  rw [e,m.loop] at xy;contradiction

def reverse (d : Dir G s) : Dir G s :=
  ⟨(d.val.2,d.val.1),d.2.2.1,d.2.1,(m.sym _ _).trans d.2.2.2⟩

theorem advance_exists (hs : RingSet G s) (d : Dir G s) :
    ∃ e : Dir G s, e.val.1 = d.val.2 ∧ e.val.2 ≠ d.val.1 := by
  have n : ∃ z ∈ hood G d.val.2 ∩ s, z ≠ d.val.1 := by
    by_contra hn
    have sub : hood G d.val.2 ∩ s ⊆ {d.val.1} :=
      fun i hi => mem_singleton.mpr (Classical.byContradiction (fun ne => hn ⟨i,hi,ne⟩))
    have := card_le_card sub
    rw [hs.2.1 _ d.2.2.1,card_singleton] at this
    omega
  obtain ⟨z,hz,ne⟩ := n
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
  exact ⟨⟨(d.val.2,z),d.2.2.1,h₂,hood_mem.mp h₁⟩,rfl,ne⟩

def advance (hs : RingSet G s) (d : Dir G s) : Dir G s := Classical.choose (m.advance_exists hs d)

theorem adv (hs : RingSet G s) (d : Dir G s) :
    (m.advance hs d).val.1 = d.val.2 ∧ (m.advance hs d).val.2 ≠ d.val.1 :=
  Classical.choose_spec (m.advance_exists hs d)

theorem inverse (hs : RingSet G s) (d e : Dir G s)
    (h : m.advance hs e = m.reverse d) : e = m.reverse (m.advance hs d) := by
  have h₁ := m.adv hs e
  rw [h] at h₁
  change d.val.2 = e.val.2 ∧ d.val.1 ≠ e.val.1 at h₁
  have h₂ := m.adv hs d
  let z := (m.advance hs d).val.2
  have he : ({d.val.1,z} : Finset Vertex) = hood G d.val.2 ∩ s := by
    apply eq_of_subset_of_card_le
    · intro j hj
      rcases mem_insert.mp hj with hj|hj
      · rw [hj];exact mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans d.2.2.2),d.2.1⟩
      · rw [mem_singleton.mp hj,← h₂.1]
        exact mem_inter.mpr ⟨hood_mem.mpr (m.advance hs d).2.2.2,(m.advance hs d).2.2.1⟩
    · rw [hs.2.1 _ d.2.2.1]
      have ne : d.val.1 ≠ z := Ne.symm h₂.2
      simp [ne]
  have hm : e.val.1 ∈ hood G d.val.2 ∩ s := by
    rw [h₁.1]
    exact mem_inter.mpr ⟨hood_mem.mpr ((m.sym _ _).trans e.2.2.2),e.2.1⟩
  rw [← he,mem_insert,mem_singleton] at hm
  exact Subtype.ext (Prod.ext (hm.resolve_left h₁.2.symm) (h₁.1.symm.trans h₂.1.symm))

theorem no_reverse (hs : RingSet G s) (d : Dir G s) (n : ℕ) :
    (m.advance hs)^[n] d ≠ m.reverse d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    rintro e
    cases n with
    | zero =>
      exact m.distinct d.2.2.2 (congrArg (fun z : Dir G s => z.val.1) e)
    | succ n =>
      cases n with
      | zero =>
        exact (m.adv hs d).2 (congrArg (fun z : Dir G s => z.val.2) e)
      | succ n =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply] at e
        exact ih n (by omega) (m.advance hs d) (m.inverse hs _ _ e)

theorem periodic (hs : RingSet G s) :
    ∃ d : Dir G s, ∃ n : ℕ, 0 < n ∧ (m.advance hs)^[n] d = d := by
  obtain ⟨x,hx⟩ := hs.1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (hood G x ∩ s).card by rw [hs.2.1 _ hx];decide)
  let d : Dir G s := ⟨(x,y),hx,(mem_inter.mp hy).2,hood_mem.mp (mem_inter.mp hy).1⟩
  let f (n : ℕ) := (m.advance hs)^[n] d
  obtain ⟨i,j,hij,ne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    by_contra h
    exact not_injective_infinite_finite f (fun i j e => Classical.byContradiction (fun ne => h ⟨i,j,e,ne⟩))
  have loop {a b : ℕ} (lt : a < b) (e : f b = f a) : (m.advance hs)^[b-a] (f a) = f a := by
    unfold f
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le]
    exact e
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨_,_,Nat.sub_pos_of_lt h,loop h hij.symm⟩
  · exact ⟨_,_,Nat.sub_pos_of_lt h,loop h hij⟩

end Mesh
end T22.Split.Layers

end


/-! A nonzero integral circulation supported on any nonempty induced
    two-regular subgraph. The face potential then separates the complement. -/

noncomputable section
open Finset T22.Drawing T22.Drawing.Atlas
open T22.Rank.Labels (Vertex)
open scoped Classical
namespace T22.Split.Layers

variable {G : AdjTable} {s : Finset Vertex} {T : Atlas}

namespace Mesh
variable (m : Mesh G) (hs : RingSet G s)
include m hs

def walk : ℕ → Dir G s → Route
  | 0,_ => []
  | n+1,d => d.val :: walk n (m.advance hs d)

theorem walk_flux (n : ℕ) (d : Dir G s) (i : Vertex) :
    flux (m.walk hs n d) i = Atlas.hit d.val.1 i - Atlas.hit ((m.advance hs)^[n] d).val.1 i := by
  induction n generalizing d with
  | zero => simp [flux,walk]
  | succ n ih =>
    rw [walk,Function.iterate_succ_apply]
    change (Atlas.hit d.val.1 i - Atlas.hit d.val.2 i) + flux (m.walk hs n (m.advance hs d)) i = _
    rw [ih,(m.adv hs d).1];ring

theorem walk_edge (n : ℕ) (d : Dir G s) (e : Vertex × Vertex) (h : e ∈ m.walk hs n d) :
    e.1 ∈ s ∧ e.2 ∈ s ∧ G e.1 e.2 = true := by
  induction n generalizing d with
  | zero => simp [walk] at h
  | succ n ih =>
    rw [walk,List.mem_cons] at h
    exact h.elim (fun t => t.symm ▸ d.2) (ih _)

theorem walk_zero (n : ℕ) (d : Dir G s) (x y : Vertex) (hx : x ∉ s) :
    wind (m.walk hs n d) x y = 0 := by
  induction n generalizing d with
  | zero => simp [wind,walk]
  | succ n ih =>
    have f : d.val.1 ≠ x := fun e => hx (e ▸ d.2.1)
    have g : d.val.2 ≠ x := fun e => hx (e ▸ d.2.2.1)
    rw [walk]
    change mark d.val.1 d.val.2 x y + wind (m.walk hs n (m.advance hs d)) x y = 0
    rw [ih]; simp [mark,Atlas.hit,f,g]

theorem walk_pos (d : Dir G s) (n : ℕ) (hn : 0 < n) :
    0 < wind (m.walk hs n d) d.val.1 d.val.2 := by
  have ne := m.distinct d.2.2.2
  have nn (k l : ℕ) : 0 ≤ wind (m.walk hs k ((m.advance hs)^[l] d)) d.val.1 d.val.2 := by
    induction k generalizing l with
    | zero => simp [wind,walk]
    | succ k ih =>
      let e := (m.advance hs)^[l] d
      have odd : ¬(e.val.1 = d.val.2 ∧ e.val.2 = d.val.1) :=
        fun h => m.no_reverse hs d l (Subtype.ext (Prod.ext h.1 h.2))
      have hmark : 0 ≤ mark e.val.1 e.val.2 d.val.1 d.val.2 := by
        unfold mark Atlas.hit
        split_ifs <;> norm_num <;> tauto
      rw [walk]
      change 0 ≤ mark e.val.1 e.val.2 d.val.1 d.val.2 +
        wind (m.walk hs k (m.advance hs e)) d.val.1 d.val.2
      exact add_nonneg hmark (by simpa only [Function.iterate_succ_apply'] using ih (l+1))
  cases n with
  | zero => omega
  | succ k =>
    rw [walk]
    change 0 < mark d.val.1 d.val.2 d.val.1 d.val.2 +
      wind (m.walk hs k (m.advance hs d)) d.val.1 d.val.2
    exact add_pos_of_pos_of_nonneg (by simp [mark,Atlas.hit,ne,ne.symm]) (nn k 1)

end Mesh

theorem wind_separates (ht : T.Sphere) (pure : T.Pure)
    (hs : RingSet (relation T) s) : ¬Linked (relation T) (support (relation T) \ s) := by
  let m := relation_mesh ht.toRegular pure
  obtain ⟨d,n,hn,e⟩ := m.periodic hs
  let L := m.walk hs n d
  have fit : T.Fits L := fun t he => relation_edge.mp (m.walk_edge hs n d t he).2.2
  obtain ⟨p,hp⟩ := ht.fill L fit (fun i => by unfold L; rw [m.walk_flux,e,sub_self])
  have turn (i j) (ij : T.edge i j) := (hp i j ij).1
  have zero {x y} (hx : x ∉ s) (xy : T.edge x y) : p x y = p y x :=
    sub_eq_zero.mp ((hp _ _ xy).2.trans (m.walk_zero hs n d _ _ hx))
  have same {x i j} (hx : x ∉ s) (xi : T.edge x i) (xj : T.edge x j) :
      p x i = p x j := by
    simpa using trace_at ht.toRegular p turn x (fun _ => 0)
      (fun _ e => by rw [zero hx (ht.rev e), sub_self, sub_self]) xi xj
  rw [relation_support ht.toRegular]
  intro conn
  have rep (x y) (xy : T.edge x y) :
      ∃ i ∈ (univ \ s : Finset Vertex), ∃ j, T.edge i j ∧ p i j = p x y := by
    obtain ⟨z,q⟩ := pure _ _ xy
    by_cases a : x ∈ s
    · have b : p x y = p y z := (turn x y xy).trans (by rw [q.a.next])
      by_cases c : y ∈ s
      · have hz : z ∉ s := fun f => Bool.false_ne_true
          ((hs.2.2 x a y c z f (relation_edge.mpr xy) (relation_edge.mpr q.b.edge)).symm.trans
            (relation_edge.mpr q.c.edge))
        exact ⟨z,by simp [hz],x,q.c.edge,(b.trans ((turn _ _ q.b.edge).trans (by rw [q.b.next]))).symm⟩
      · exact ⟨y,by simp [c],z,q.b.edge,b.symm⟩
    · exact ⟨x,by simp [a],y,xy,rfl⟩
  let x := d.val.1
  let y := d.val.2
  have xy : T.edge x y := relation_edge.mp d.2.2.2
  obtain ⟨a,ha,b,ab,pab⟩ := rep x y xy
  obtain ⟨c,hc,f,cf,pcf⟩ := rep y x (ht.rev xy)
  let P := fun i => ∀ j, T.edge i j → p i j = p x y
  have step : ClosedOn (relation T) (univ \ s) P := by
    intro i j hi hj he hpi k jk
    have ij := relation_edge.mp he
    exact (same (mem_sdiff.mp hj).2 jk (ht.rev ij)).trans
      ((zero (mem_sdiff.mp hi).2 ij).symm.trans (hpi j ij))
  have pa : P a := fun _ ax => (same (mem_sdiff.mp ha).2 ax ab).trans pab
  have heq : p y x = p x y := pcf.symm.trans (conn P step a ha pa c hc f cf)
  have z : 0 < p x y - p y x := (m.walk_pos hs d n hn).trans_eq (hp x y xy).2.symm
  rw [heq,sub_self] at z
  exact (lt_irrefl _) z

theorem sphere_separation (ht : T.Sphere) (pure : T.Pure) : Separates (relation T) :=
  fun _ hs => wind_separates ht pure hs

end T22.Split.Layers

end
