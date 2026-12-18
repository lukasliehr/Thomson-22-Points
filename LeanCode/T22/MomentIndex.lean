import T22.MomentOrbit

/-! Compute each stamp transport once. Every use of the same graph
is then checked on short natural indices. Out-of-range indices carry
the absent stamp on both sides. -/
noncomputable section
namespace T22.Moment
open Endgame Census Rank.Labels

def imageIndex (p : List ℕ) (i : ℕ) := p.getD i i

def relabelOK (m : Mesh) (σ : Equiv.Perm Vertex) (p : List ℕ) :=
  (slots m).length = p.length ∧
    (List.range p.length).all (fun i =>
      stamp m σ i == stamp m (Equiv.refl _) (imageIndex p i)) = true

theorem eq_index {m : Mesh} {σ : Equiv.Perm Vertex} {p : List ℕ}
    (h : relabelOK m σ p) (i : ℕ) :
    stamp m σ i = stamp m (Equiv.refl _) (imageIndex p i) :=
  if hlt : i < p.length then
    eq_of_beq (List.all_eq_true.mp h.2 i (List.mem_range.mpr hlt))
  else
    have hn := Nat.le_of_not_gt hlt
    have hm : (slots m).length ≤ i := h.1.trans_le hn
    by simp only [stamp,imageIndex,List.getD_eq_getElem?_getD,List.getElem?_eq_none hn,
       Option.getD_none,List.getElem?_eq_none hm,Option.map_none]

def Indexed (p : List ℕ) (c d : Condition) :=
  (c.inserted.map (imageIndex p)).Perm d.inserted ∧
  (c.fixed.map (imageIndex p)).Perm d.fixed ∧
  (c.group.map (imageIndex p)).Perm d.group ∧ c.minimum = d.minimum

theorem Indexed.correct {r : Row} {σ : Equiv.Perm Vertex} {p : List ℕ} {c d : Condition}
    (h : relabelOK r.mesh σ p) (v : Indexed p c d) : Matches r σ c d :=
  have step (a b : List ℕ) (e : (a.map (imageIndex p)).Perm b) :
      (a.map (stamp r.mesh σ)).Perm (b.map (stamp r.mesh (Equiv.refl _))) :=
    by simpa only [List.map_map,Function.comp_def,← eq_index h] using
      e.map (stamp r.mesh (Equiv.refl _))
  ⟨step _ _ v.1,step _ _ v.2.1,step _ _ v.2.2.1,v.2.2.2⟩

end T22.Moment
