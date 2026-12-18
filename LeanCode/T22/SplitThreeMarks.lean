import T22.SplitThreeTrail
noncomputable section
namespace T22.Split.Layers
open Finset T22.Rank.Labels
variable {H : AdjTable} {u v a b : Vertex} {n q : ℕ}
namespace Contractible
variable (h : Contractible H u v a b)
include h
theorem selected_three (rule : Pivot (fours (merge H u v)) (n+1) H u v) (best : Best H u v) (hn : n < 22) 
    (e : Same (T22.Rank.Labels.edge q) (merge H u v)) (hq : Vacant q n) (high : 3 ≤ fours (T22.Rank.Labels.edge q)) : 
    ∃ (i u v : Vertex) (C : Vertex → Bool), ¬Excluded (T22.Rank.Labels.edge q) i ∧
       ActiveCut (T22.Rank.Labels.edge q) i u v C ∧
       fours (T22.Rank.Labels.edge q) + (n+1) ≤ 24 + isFour (T22.Rank.Labels.edge q) u + isFour (T22.Rank.Labels.edge q) v ∧
       ∃ c, (hood (detached (T22.Rank.Labels.edge q) n i u v C c) (vertex n)).card = 4 ∧
       CountWitnesses (fours (T22.Rank.Labels.edge q)) (n+1) H i (vertex n) (detached (T22.Rank.Labels.edge q) n i u v C c) := by
  obtain ⟨p,fresh,ep⟩ := hq.rename e h.merged_sym merged_deleted
  have c := h.rename p
  have t : T22.Rank.Labels.edge q = merge (pull H p) (p.symm u) (p.symm v) := by
    rw [← pull_merge]
    exact funext fun i => funext fun j => ep i j
  have hv : (p.symm v).val = n :=
    have heq : p.symm v = vertex n := by rw [← fresh,p.symm_apply_apply]
    by rw [heq]; exact Nat.mod_eq_of_lt hn
  have count : fours (T22.Rank.Labels.edge q) = fours (merge H u v) :=
      (T22.Split.counts (σ:=p) (f:=fun i => (hood (T22.Rank.Labels.edge q) i).card)
       (t:=fun i => (hood (merge H u v) i).card) (degree_rename ep)).1
  refine ⟨p.symm u,p.symm a,p.symm b,(pull H p) (p.symm v),?_,?_,?_,?_⟩
  · exact fun t => t.elim
      (fun e => h.no_shortcut best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
      (fun e => h.no_tie best (by simpa only [p.apply_symm_apply] using (
        e.rename (p := p) (H := merge H u v) ep)))
  · rw [t]; exact c.active
  · have see (x : Vertex) (hx : x=a ∨ x=b) :
        isFour (T22.Rank.Labels.edge q) (p.symm x) = five H x := by
      have v := h.common_val hx
      unfold isFour five
      rw [degree_rename ep,p.apply_symm_apply]
      split_ifs <;> omega
    rw [count,see a (.inl rfl),see b (.inr rfl)]
    exact rule.markers a b h.corners
  · rw [t]
    obtain ⟨k,kg⟩ : ∃ k, (hood H (p (exchange (p.symm u) (p.symm v) k (p.symm v)))).card = 4 :=
      (rule.endpoint (high.trans_eq count)).elim
        (fun l => ⟨false,by simpa [exchange] using l⟩)
        (fun l => ⟨true,by simpa [exchange] using l⟩)
    let r := exchange (p.symm u) (p.symm v) k
    have hr : ∀ i j, detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k i j =
        H (p (r i)) (p (r j)) := c.positions hv k
    have eq : fours (merge (pull H p) (p.symm u) (p.symm v)) = fours (merge H u v) :=
      by rw [←t];exact (T22.Split.counts (σ:=p) (f:=fun i => (hood (T22.Rank.Labels.edge q) i).card)
             (t:=fun i => (hood (merge H u v) i).card) (degree_rename ep)).1
    have rule' := eq.symm ▸ rule
    have ev : vertex n = p.symm v := by rw [← fresh,p.symm_apply_apply]
    have cc : (hood (detached (merge (pull H p) (p.symm u) (p.symm v)) n
        (p.symm u) (p.symm a) (p.symm b) ((pull H p) (p.symm v)) k) (vertex n)).card = 4 :=
      (degree_rename (p:=r.trans p) hr _).trans (by rw [ev]; exact kg)
    refine ⟨k,cc,⟨⟨r.trans p,hr⟩,Best.move (p := r.trans p) hr ?_⟩,Pivot.move (p:=r.trans p) hr ?_⟩
    all_goals cases k <;> simp only [ev,r,exchange,Equiv.trans_apply,if_false,if_true,
      Bool.false_eq_true,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.refl_apply,
      p.apply_symm_apply] <;> first | exact best | exact best.swap | exact rule' | exact rule'.swap


end Contractible

end T22.Split.Layers

namespace T22.Split.Three
open Layers Finset T22.Rank.Labels
open Stars (First Selected)
variable {n q : ℕ} {S : Finset Vertex}
def Covers (n q : ℕ) (children : Graph → Prop) :=
  Vacant q n ∧ 3 ≤ fours (edge q) ∧
    ∀ _pair : Paired (edge q), ∀ i j a b, edge q i j = true → Corners (edge q) i j a b →
      fours (edge q)+(n+1) ≤ 24 + isFour (edge q) a + isFour (edge q) b →
      Best (star (edge q) n i j) i (vertex n) →
      Budget (star (edge q) n i j) (n+1) →
      ∃ t, Same (star (edge q) n i j) (edge t) ∧ children t

def Sweep (n q : ℕ) (S : Finset Vertex) (children : Graph → Prop) :=
  Paired (edge q) → ∀ a b i j, First S (n+1) a b → edge q i j = true → Corners (edge q) i j a b →
    Best (star (edge q) n i j) i (vertex n) →
    Budget (star (edge q) n i j) (n+1) →
    ∃ t, Same (star (edge q) n i j) (edge t) ∧ children t

theorem Sweep.covers {children : Graph → Prop} (run : Sweep n q S children)
    (hn : n < 22) (free : Vacant q n) (s : Selected (edge q) S) (many : 25 ≤ S.card+(n+1)) :
    Covers n q children :=
  ⟨free,by have := s.bound;omega,fun pair i j a b e c m =>
    (s.first many c.1 m).elim
      (fun h => run pair a b i j h e c)
      (fun h => run pair b a i j h e ⟨c.1.symm,c.2.2.2.1,c.2.2.2.2,c.2.1,c.2.2.1⟩)⟩

theorem Covers.advance {children : Graph → Prop} (w : Covers n q children)
    {H : AdjTable} {u v a b : Vertex}
    (hn : n < 22) (c : Contractible H u v a b) (best : Best H u v)
    (rule : Pivot (fours (merge H u v)) (n+1) H u v)
    (pair : Paired (merge H u v))
    (same : Same (edge q) (merge H u v)) (cap : Budget H (n+1)) :
    ∃ g, Same (edge g) H ∧ children g :=
  let ⟨i,a,b,_,_,cut,bound,k,one,info⟩ := c.selected_three rule best hn same w.1 w.2.1
  have h : Paired (edge q) := by obtain ⟨p,e⟩ := same;exact pair.move e
  let ⟨j,e,ja,jb,eq⟩ := cut.asStar hn h one
  have properties : CountWitnesses (fours (edge q)) (n+1) H i (vertex n) (star (edge q) n i j) := eq ▸ info
  let ⟨iso,selected⟩ := properties.1
  let ⟨g,hg,ok⟩ := w.2.2 h i j a b e ⟨cut.2.2.1,cut.1,ja,cut.2.1,jb⟩ bound selected
    (cap.pull iso)
  ⟨g,transfer hg iso,ok⟩

end T22.Split.Three
#print axioms T22.Split.Three.Covers.advance
