import T22.SplitStrict

/-! Resolve the two possible endpoint-degree types on the original
mesh, and transport the result to any selected labelled candidate. -/
noncomputable section
namespace T22.Split.Strict
open Layers Rank.Labels Finset

def Form (G : AdjTable) :=
  ∀ x y a b, Corners G x y a b → Best G x y → Shape G x y

variable {G H : AdjTable} {x y a b : Vertex} {p : Equiv.Perm Vertex} {n : ℕ}

theorem form (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (cap : Limited G)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    Form G := by
  intro x y a b corners best
  by_cases low : ∀ i ∈ support G, 5 ≤ (hood G i).card
  · obtain ⟨u,v,e,du,dv⟩ := m.pair_good sup sep low weight
    obtain ⟨r,s,c⟩ := m.contract_of_good e
    have rank' := best a b corners u v r s e c.corners
    have minx := low _ (m.vertex corners.2.1)
    have miny := low _ (m.vertex corners.2.2.1)
    have lr := cap r
    have ls := cap s
    have no : fours G = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      have eq := (mem_filter.mp hi).2
      have e : 0 < (hood G i).card := by omega
      obtain ⟨j,h⟩ := card_pos.mp e
      have := low _ (m.vertex (hood_mem.mp h))
      omega
    unfold rank priority at rank'
    exact .inr (by omega)
  · obtain ⟨u,absent⟩ := not_forall.mp low
    obtain ⟨active,ne⟩ := Classical.not_imp.mp absent
    have du : (hood G u).card = 4 := by have := m.min u active; omega
    obtain ⟨v,e⟩ := m.at_min sup sep hn active (by omega)
      (fun i hi => du.trans_le (m.min i hi))
    obtain ⟨r,s,c⟩ := m.contract_of_good e
    have bound := best a b corners u v r s e c.corners
    left
    exact priority4 (a:=(hood G a).card) (b:=(hood G b).card)
      (by simpa only [rank,du] using bound)
      (m.min _ (m.vertex corners.2.1)) (m.min _ (m.vertex corners.2.2.1))
      (cap v) (cap r) (cap s)

theorem Form.move (f : Form H) (s : Same G H) : Form G := by
  obtain ⟨p,e⟩ := s
  intro i j a b c best
  have new : Best H (p i) (p j) :=
    Best.move (p:=p.symm) (fun x y => by simpa using (e (p.symm x) (p.symm y)).symm)
      (by simpa using best)
  simpa only [Shape,degree_rename e,same_four e] using f _ _ _ _ (transfer_corners e c) new

theorem Permit.move (h : Permit H n (p x))
    (e : ∀ i j, G i j = H (p i) (p j)) : Permit G n x := by
  obtain ⟨a,b,xa,xb,ab,nab,c⟩ := h
  have se : sevens G = sevens H := by
    have z := same_joint e
    rw [joint,joint,same_four e] at z
    omega
  refine ⟨p.symm a,p.symm b,?_,?_,p.symm.injective.ne ab,?_,?_⟩
  · simpa only [e,p.apply_symm_apply] using xa
  · simpa only [e,p.apply_symm_apply] using xb
  · simpa only [e,p.apply_symm_apply] using nab
  · simpa only [Enough,isFour,same_four e,se,degree_rename e,p.apply_symm_apply] using c

theorem permission (h : Contractible G x y a b)
    (cap : ∀ i, (hood G i).card ≤ 7) (strict : JointLimit 3 (n+1) G)
    (shape : Shape G x y) : Permit (merge G x y) n x := by
  refine ⟨a,b,h.mark_a,h.mark_b,h.ab,h.marked_nonedge,?_⟩
  have paid := h.charge_markers
  have e := h.head_size
  rcases shape with f|⟨dx,dy,no⟩
  · left
    have one : isFour (merge G x y) x + 1 ≤ isFour G x + isFour G y := by
      rcases h.pivots with z|z
      · exact z
      · rcases f with k|k
        · have t := z.2.1;simp [isFour,k] at t
        · have t := z.2.2;simp [isFour,k] at t
    unfold Enough
    by_cases active : 24 ≤ fours G+(n+1)
    · have x := h.joint_markers cap f
      have y := strict active
      unfold joint at x y
      omega
    · omega
  · have v : (hood (merge G x y) x).card=6 := by omega
    have t : isFour (merge G x y) x = 0 := by simp [isFour,v]
    exact .inr ⟨v,by omega⟩

end T22.Split.Strict
#print axioms T22.Split.Strict.form
#print axioms T22.Split.Strict.permission
