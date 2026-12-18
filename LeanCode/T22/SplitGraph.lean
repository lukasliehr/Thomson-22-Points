import T22.FaceReduction
import Mathlib.Order.Interval.Finset.Fin

/-! Adapted to 22 labels from the server proofs in Thomson17-Verify, modules MapMerge MapActive MapExpand. -/
noncomputable section
open T22.Rank.Labels T22.Drawing
open scoped Classical
namespace T22.Split.Layers

abbrev Graph := Nat
abbrev AdjTable := Vertex → Vertex → Bool
def relation (T : Atlas) : AdjTable := fun i j => decide (T.edge i j)

def ActiveCut (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) : Prop :=
  G i u = true ∧ G i v = true ∧ u ≠ v ∧ G u v = false ∧
    (∀ a b, G i a = true → G i b = true → a ≠ u → a ≠ v → b ≠ u → b ≠ v →
      G a b = true → C a = C b) ∧
    (∃ a, G i a = true ∧ a ≠ u ∧ a ≠ v ∧ C a = true) ∧
    (∃ b, G i b = true ∧ b ≠ u ∧ b ≠ v ∧ C b = false)

def off (G : AdjTable) (i u v x : Vertex) := G i x = true ∧ x ≠ u ∧ x ≠ v

def Same (G H : AdjTable) := ∃ σ : Equiv.Perm Vertex, ∀ i j, G i j = H (σ i) (σ j)

def innerArc (G : AdjTable) (i u v : Vertex) (C : Vertex → Bool) (c : Bool) (a : Vertex) :=
  G i a && (a != u) && (a != v) && (C a == c)

def detached (G : AdjTable) (n : ℕ) (i u v : Vertex) (C : Vertex → Bool) (c : Bool)
    (a b : Vertex) : Bool :=
  let near := fun j => (j == i) || (j == u) || (j == v) || innerArc G i u v C c j
  let move := innerArc G i u v C c
  if a.val == n then near b
  else if b.val == n then near a
  else G a b && !(((a == i) && move b) || ((b == i) && move a))

def SplitOf (q : Graph) (n : ℕ) (H : AdjTable) : Prop :=
  ∃ (i u v : Vertex) (C : Vertex → Bool), i.val < n ∧ ActiveCut (edge q) i u v C ∧
    ∀ c, Same (detached (edge q) n i u v C c) H

def octahedral (i j : Vertex) : Bool :=
  Nat.blt i.val 6 && Nat.blt j.val 6 && !(Nat.beq (i.val / 2) (j.val / 2))

def Prefix (n : ℕ) (q : Graph) : Prop :=
  ∀ i : Vertex, i.val < n → ∃ j, edge q i j = true


end T22.Split.Layers
end


/-! Interface from a contractible edge to the concrete cyclic split
    checker.  Maps may be labeled arbitrarily on the active prefix. -/
noncomputable section
open T22.Rank.Labels (Vertex edge vertex)
open Finset
open scoped Classical

namespace T22.Split.Layers
variable {G H : AdjTable} {q : Graph} {n : ℕ}
variable {u v a b : Vertex}

def support (G : AdjTable) : Finset Vertex := univ.filter fun i => ∃ j, G i j = true

@[simp] theorem mem_support {i} : i ∈ support G ↔ ∃ j, G i j = true := by simp [support]

theorem matches_support {p : Equiv.Perm Vertex} (hp : ∀ i j, edge q i j = G (p i) (p j))
    (i : Vertex) : i ∈ support (edge q) ↔ p i ∈ support G := by
  rw [mem_support,mem_support]
  exact ⟨fun ⟨j,hj⟩ => ⟨p j,(hp i j).symm.trans hj⟩,
    fun ⟨j,hj⟩ => ⟨p.symm j,by rw [hp,p.apply_symm_apply,hj]⟩⟩

theorem Prefix.positions (h : Prefix n q) (hn : n < 22)
    (size : (support G).card = n) {p : Equiv.Perm Vertex}
    (hp : ∀ i j, edge q i j = G (p i) (p j)) (i : Vertex) :
    p i ∈ support G ↔ i.val < n := by
  have hn' : (vertex n).val = n := Nat.mod_eq_of_lt hn
  have sub : Iio (vertex n) ⊆ support (edge q) :=
    fun j hj => mem_support.mpr (h j ((Fin.lt_def.mp (mem_Iio.mp hj)).trans_eq hn'))
  have sz : (support (edge q)).card = (support G).card := by
    refine card_bij (fun i _ => p i) (fun i t => (matches_support hp i).mp t)
      (fun _ _ _ _ t => p.injective t) ?_
    intro j hj
    exact ⟨p.symm j,(matches_support hp _).mpr (by simpa using hj),p.apply_symm_apply _⟩
  have t := eq_of_subset_of_card_le sub (by rw [sz,size,Fin.card_Iio,hn'])
  rw [← matches_support hp,←t,mem_Iio,Fin.lt_def,hn']

theorem away_swap (G : AdjTable) (sym : ∀ i j, G i j = G j i)
    {x y} (hx : x ∉ support G) (hy : y ∉ support G) (i j) :
    G (Equiv.swap x y i) (Equiv.swap x y j) = G i j := by
  have h (z k) : G (Equiv.swap x y z) k = G z k := by
    have a : G x k = false := Bool.eq_false_iff.mpr fun e => hx (mem_support.mpr ⟨k,e⟩)
    have b : G y k = false := Bool.eq_false_iff.mpr fun e => hy (mem_support.mpr ⟨k,e⟩)
    by_cases h₁ : z = x
    · rw [h₁,Equiv.swap_apply_left,a,b]
    by_cases h₂ : z = y
    · rw [h₂,Equiv.swap_apply_right,a,b]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [h,sym,h,sym]

theorem Prefix.rename (h : Prefix n q) (hn : n < 22) (e : Same (edge q) G)
    (size : (support G).card = n) (sym : ∀ i j, G i j = G j i)
    (hv : v ∉ support G) : ∃ p : Equiv.Perm Vertex,
    p (vertex n) = v ∧ ∀ i j, edge q i j = G (p i) (p j) := by
  obtain ⟨p,hp⟩ := e
  have t : p (vertex n) ∉ support G := by
    rw [h.positions hn size hp]
    exact not_lt.mpr (le_of_eq (Nat.mod_eq_of_lt hn).symm)
  exact ⟨p.trans (Equiv.swap (p (vertex n)) v),Equiv.swap_apply_left _ _,
    fun i j => (hp i j).trans (away_swap G sym t hv _ _).symm⟩

def merge (H : AdjTable) (u v i j : Vertex) : Bool :=
  if i = v ∨ j = v ∨ i = j then false
  else if i = u then H u j || H v j
  else if j = u then H i u || H i v
  else H i j

structure Contractible (H : AdjTable) (u v a b : Vertex) : Prop where
  sym : ∀ i j, H i j = H j i
  loop : ∀ i, H i i = false
  edge : H u v = true
  ab : a ≠ b
  common : ∀ i, H u i = true ∧ H v i = true ↔ i = a ∨ i = b
  nonedge : H a b = false
  left : ∃ i, i ≠ v ∧ H u i = true ∧ H v i = false
  right : ∃ j, j ≠ u ∧ H u j = false ∧ H v j = true
  square : ∀ i j, i ≠ v → j ≠ u →
    H u i = true → H v i = false → H u j = false → H v j = true → H i j = false

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem distinct : u ≠ v := fun e => by
  have ht := h.edge
  rw [e,h.loop] at ht
  contradiction

theorem merged_sym (i j) : merge H u v i j = merge H u v j i := by
  unfold merge
  by_cases e : i = v ∨ j = v ∨ i = j
  · rw [if_pos e,if_pos (by grind)]
  rw [if_neg e,if_neg (show ¬ (j = v ∨ i = v ∨ j = i) by grind)]
  split_ifs <;> first | rfl | grind [h.sym]

omit h in
theorem merged_deleted : v ∉ support (merge H u v) := by simp [merge]

theorem merged_neighbor {x} : merge H u v u x = true ↔
    x ≠ u ∧ x ≠ v ∧ (H u x = true ∨ H v x = true) := by
  by_cases xu : x = u
  · simp [merge,xu]
  by_cases xv : x = v
  · simp [merge,xv]
  simp [merge,h.distinct,xu,Ne.symm xu,xv]

theorem marker {x} (hx : x = a ∨ x = b) :
    x ≠ u ∧ x ≠ v ∧ H u x = true ∧ H v x = true :=
  have z := (h.common x).mpr hx
  ⟨fun e => by have := z.1; rw [e,h.loop] at this; contradiction,
    fun e => by have := z.2; rw [e,h.loop] at this; contradiction,z⟩

theorem mark_a : merge H u v u a = true :=
  let ⟨ha,hv,e,_⟩ := h.marker (Or.inl rfl : a=a ∨ a=b)
  h.merged_neighbor.mpr ⟨ha,hv,Or.inl e⟩

theorem mark_b : merge H u v u b = true :=
  let ⟨ha,hv,e,_⟩ := h.marker (Or.inr rfl : b=a ∨ b=b)
  h.merged_neighbor.mpr ⟨ha,hv,Or.inl e⟩

theorem marked_nonedge : merge H u v a b = false :=
  let ⟨au,av,_⟩ := h.marker (Or.inl rfl : a=a ∨ a=b)
  let ⟨bu,bv,_⟩ := h.marker (Or.inr rfl : b=a ∨ b=b)
  by simp [merge,au,av,bu,bv,h.ab,h.nonedge]

end Contractible
end T22.Split.Layers

end


/-! Contracting an edge leaves precisely the bipartition expected by
    the certified split at its merged vertex. -/

noncomputable section
open T22.Rank.Labels (Vertex edge vertex)
open scoped Classical
namespace T22.Split.Layers

variable {H : AdjTable} {u v a b : Vertex}

def pull (H : AdjTable) (p : Equiv.Perm Vertex) : AdjTable := fun i j => H (p i) (p j)

theorem pull_merge (H : AdjTable) (p : Equiv.Perm Vertex) (u v) :
    pull (merge H u v) p = merge (pull H p) (p.symm u) (p.symm v) := by
  funext i j
  simp [pull, merge,Equiv.eq_symm_apply,p.injective.eq_iff]

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem rename (p : Equiv.Perm Vertex) : Contractible (pull H p)
    (p.symm u) (p.symm v) (p.symm a) (p.symm b) := by
  refine ⟨fun _ _ => h.sym _ _,fun _ => h.loop _,?_,p.symm.injective.ne h.ab,
    ?_,?_,?_,?_,?_⟩
  · simp [pull,h.edge]
  · intro i;simpa [pull,Equiv.eq_symm_apply] using h.common (p i)
  · simp [pull,h.nonedge]
  · obtain ⟨i,hi,li,ri⟩ := h.left
    exact ⟨p.symm i,p.symm.injective.ne hi,by simp [pull,li],by simp [pull,ri]⟩
  · obtain ⟨j,hj,lj,rj⟩ := h.right
    exact ⟨p.symm j,p.symm.injective.ne hj,by simp [pull,lj],by simp [pull,rj]⟩
  · intro i j
    simpa [pull,Equiv.eq_symm_apply] using h.square (p i) (p j)

theorem exclusive {x} (hx : off (merge H u v) u a b x) :
    x ≠ u ∧ x ≠ v ∧ (H u x = true ∧ H v x = false ∨ H u x = false ∧ H v x = true) := by
  obtain ⟨xu,xv,t⟩ := h.merged_neighbor.mp hx.1
  have f : ¬(H u x = true ∧ H v x = true) := fun e =>
    ((h.common x).mp e).elim hx.2.1 hx.2.2
  exact ⟨xu,xv,t.elim (fun z => Or.inl ⟨z,Bool.eq_false_iff.mpr (fun b => f ⟨z,b⟩)⟩)
    (fun z => Or.inr ⟨Bool.eq_false_iff.mpr (fun a => f ⟨a,z⟩),z⟩)⟩

theorem active : ActiveCut (merge H u v) u a b (H v) := by
  refine ⟨h.mark_a,h.mark_b,h.ab,h.marked_nonedge,?_,?_,?_⟩
  · intro x y ex ey xa xb ya yb xy
    obtain ⟨xu,xv,tx⟩ := h.exclusive ⟨ex,xa,xb⟩
    obtain ⟨yu,yv,ty⟩ := h.exclusive ⟨ey,ya,yb⟩
    by_cases e : x = y
    · rw [e]
    have he : H x y = true := by simpa [merge,xv,yv,e,xu,yu] using xy
    rcases tx with ⟨l,r⟩|⟨l,r⟩ <;> rcases ty with ⟨s,t⟩|⟨s,t⟩
    · rw [r,t]
    · have := h.square x y xv yu l r s t
      simp [he] at this
    · have := h.square y x yv xu s t l r
      rw [h.sym,he] at this; contradiction
    · rw [r,t]
  · obtain ⟨j,hj,lj,rj⟩ := h.right
    have ne : j ≠ v := fun e => by rw [e,h.loop] at rj;contradiction
    have no : ¬(j = a ∨ j = b) := fun e => by
      have t := ((h.common j).mpr e).1
      rw [lj] at t;contradiction
    exact ⟨j,h.merged_neighbor.mpr ⟨hj,ne,Or.inr rj⟩,fun e => no (Or.inl e),
      fun e => no (Or.inr e),rj⟩
  · obtain ⟨j,hj,lj,rj⟩ := h.left
    have ne : j ≠ u := fun e => by rw [e,h.loop] at lj;contradiction
    have no : ¬(j = a ∨ j = b) := fun e => by
      have t := ((h.common j).mpr e).2
      rw [rj] at t;contradiction
    exact ⟨j,h.merged_neighbor.mpr ⟨ne,hj,Or.inl lj⟩,fun e => no (Or.inl e),
      fun e => no (Or.inr e),rj⟩

end Contractible
end T22.Split.Layers

end


/-! An inverse contraction is one of the split operations checked by C09. -/
noncomputable section
open T22.Rank.Labels (Vertex edge vertex)
open scoped Classical

namespace T22.Split.Layers
variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}

def exchange (u v : Vertex) (c : Bool) : Equiv.Perm Vertex :=
  if c then Equiv.refl _ else Equiv.swap u v

namespace Contractible
variable (h : Contractible H u v a b)
include h

theorem flag (x : Vertex) : ((x == a) || (x == b)) = (H u x && H v x) := by
  apply Bool.eq_iff_iff.mpr
  simp [h.common]

theorem inner (x : Vertex) (c : Bool) :
    innerArc (merge H u v) u a b (H v) c x =
    (merge H u v u x && !(H u x && H v x) && (H v x == c)) := by
  rw [← h.flag]
  unfold innerArc
  cases p : (x == a) <;> cases q : (x == b) <;>
    simp only [bne_eq,p,q,Bool.not_true,Bool.not_false,Bool.false_or,Bool.true_or,
      Bool.and_false,Bool.and_true]

theorem outside {x} (xu : x ≠ u) (xv : x ≠ v) :
    merge H u v u x = (H u x || H v x) ∧ ∀ c, exchange u v c x = x := by
  refine ⟨by simp [merge,h.distinct,xv,xu.symm],?_⟩
  intro c; cases c <;> simp [exchange,Equiv.swap_apply_of_ne_of_ne xu xv]

theorem near (x : Vertex) (c : Bool) :
    ((x == u) || (x == a) || (x == b) || innerArc (merge H u v) u a b (H v) c x) =
    H (exchange u v c v) (exchange u v c x) := by
  rw [Bool.or_assoc (x == u) (x == a),h.flag,h.inner]
  by_cases xu : x = u
  · subst x
    cases c <;> simp [exchange,h.edge,(h.sym v u).trans h.edge]
  by_cases xv : x = v
  · subst x
    cases c <;> simp [exchange,h.distinct.symm,h.loop,merge]
  obtain ⟨e,f⟩ := h.outside xu xv
  rw [e,f]
  cases c <;> cases p : H u x <;> cases q : H v x <;> simp [exchange,xu,p,q]

theorem stays (x : Vertex) (xv : x ≠ v) (c : Bool) :
    (merge H u v u x && !innerArc (merge H u v) u a b (H v) c x) =
    H (exchange u v c u) (exchange u v c x) := by
  by_cases xu : x = u
  · subst x
    simp [merge,h.loop]
  obtain ⟨e,f⟩ := h.outside xu xv
  rw [h.inner,e,f]
  cases c <;> cases p : H u x <;> cases q : H v x <;> simp [exchange,p,q]

theorem expand (hv : v.val = n) (c : Bool) :
    Same (detached (merge H u v) n u a b (H v) c) H := by
  refine ⟨exchange u v c,fun i j => ?_⟩
  unfold detached
  dsimp only
  have eq (z : Vertex) : (z.val == n) = true ↔ z = v := by
    rw [beq_iff_eq,← hv]; exact Fin.val_inj
  by_cases iv : i = v
  · rw [if_pos ((eq i).mpr iv),iv]
    exact h.near _ _
  rw [if_neg (mt (eq i).mp iv)]
  by_cases jv : j = v
  · rw [if_pos ((eq j).mpr jv),jv,h.sym]
    exact h.near _ _
  rw [if_neg (mt (eq j).mp jv)]
  by_cases iu : i = u
  · subst i
    by_cases ju : j = u
    · subst j; simp [merge,h.loop]
    simpa [show (j == u) = false by simp [ju]] using h.stays j jv c
  by_cases ju : j = u
  · subst j
    rw [h.merged_sym,h.sym]
    simpa [show (i == u) = false by simp [iu]] using h.stays i iv c
  rw [(h.outside iu iv).2,(h.outside ju jv).2]
  by_cases ij : i = j
  · subst j; simp [merge,h.loop]
  simp [merge,iv,jv,iu,ju,ij]

theorem inverse_split (hn : n < 22) (size : (support (merge H u v)).card = n)
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Prefix n q) : SplitOf q n H := by
  obtain ⟨p,fresh,ep⟩ := hq.rename hn e size h.merged_sym merged_deleted
  have c := h.rename p
  have t : T22.Rank.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have hl : (p.symm u).val < n := by
    rw [← hq.positions hn size ep, p.apply_symm_apply]
    exact mem_support.mpr ⟨a,h.mark_a⟩
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),hl,?_,fun k => ?_⟩
  · rw [t]; exact c.active
  · rw [t]
    obtain ⟨r,hr⟩ := c.expand hv k
    exact ⟨r.trans p,hr⟩

end Contractible
end T22.Split.Layers

end

namespace T22.Split.Layers
open T22.Rank.Labels (Vertex)
inductive Stack : ℕ → AdjTable → Prop where
  | oct {G : AdjTable} (h : Same octahedral G) : Stack 6 G
  | contract {n : ℕ} {H : AdjTable} {u v a b : Vertex}
      (h : Contractible H u v a b)
      (size : (support (merge H u v)).card = n)
      (prev : Stack n (merge H u v)) : Stack (n+1) H

end T22.Split.Layers
