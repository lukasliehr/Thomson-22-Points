import T22.SplitJointRule

/-! A two-seven threshold applies even just below the active range.
If a direct subdivision does not enter the active range, its two
markers must remove enough fours. Otherwise its surviving sevens
force the same conclusion by the joint bound. -/
noncomputable section
namespace T22.Split.Boost
open Layers Stars Rank.Labels Finset

variable {n q h : ℕ} {i j a b : Vertex}

theorem pivot (hn : n < 22) (free : Vacant q n) (ij : edge q i j = true) :
    (hood (Layers.star (edge q) n i j) i).card = (hood (edge q) i).card := by
  let z := vertex n
  let p := Equiv.swap j z
  have fresh : z.val=n := Nat.mod_eq_of_lt hn
  have jz : j ≠ z := (Sharing.away free ij).2
  have hi := (Sharing.away_val free hn ij).1
  have low := Sharing.distinct ij
  have mv (k : Vertex) : Layers.star (edge q) n i j i k = edge q i (p k) := by
    by_cases e : k=j
    · simp [e,Layers.star,p,hi,(Sharing.away_val free hn ij).2,show edge q i z=false from free i]
    by_cases f : k=z
    · simp [f,Layers.star,p,hi,fresh,rim,ij]
    have off : k.val≠n := fun g => f (Fin.ext (g.trans fresh.symm))
    simp [p,Equiv.swap_apply_of_ne_of_ne e f,Layers.star,hi,off,e,low]
  exact card_bij (fun k _ => p k)
    (fun k hk => hood_mem.mpr ((mv k).symm.trans (hood_mem.mp hk)))
    (fun _ _ _ _ eq => p.injective eq)
    (fun k hk => ⟨p.symm k,hood_mem.mpr ((mv _).trans (by simpa using hood_mem.mp hk)),
      p.apply_symm_apply _⟩)

theorem common (pair : Paired (edge q)) (ij : edge q i j = true)
    (corn : Corners (edge q) i j a b) (k : Vertex) :
    (edge q i k && edge q j k) = true ↔ k=a ∨ k=b := by
  have e := pair_of_card (pair i j ij)
    (mem_inter.mpr ⟨hood_mem.mpr corn.2.1,hood_mem.mpr corn.2.2.1⟩)
    (mem_inter.mpr ⟨hood_mem.mpr corn.2.2.2.1,hood_mem.mpr corn.2.2.2.2⟩)
    corn.1
  simpa only [mem_inter,hood_mem,mem_insert,mem_singleton,Bool.and_eq_true]
    using (show k ∈ hood (edge q) i ∩ hood (edge q) j ↔ k ∈ ({a,b} : Finset Vertex) by rw [e])

theorem inserted (hn : n < 22) (pair : Paired (edge q)) (ij : edge q i j = true)
    (corn : Corners (edge q) i j a b) :
    (hood (Layers.star (edge q) n i j) (vertex n)).card = 4 := by
  have ex : hood (Layers.star (edge q) n i j) (vertex n) = {i,j,a,b} := by
    ext k
    simp only [hood_mem,Layers.star,show (vertex n).val=n from Nat.mod_eq_of_lt hn,beq_self_eq_true,
      if_true,rim,Bool.or_eq_true,beq_iff_eq,common pair ij corn,mem_insert,mem_singleton]
    tauto
  rw [ex]
  simp [Sharing.distinct ij,Sharing.distinct corn.2.1,Sharing.distinct corn.2.2.1,
    Sharing.distinct corn.2.2.2.1,Sharing.distinct corn.2.2.2.2,corn.1]

theorem other (hn : n < 22) (free : Vacant q n) (pair : Paired (edge q))
    (ij : edge q i j = true) (corn : Corners (edge q) i j a b)
    (k : Vertex) (kf : k ≠ vertex n) (ka : k≠a) (kb : k≠b) :
    (hood (Layers.star (edge q) n i j) k).card = (hood (edge q) k).card := by
  by_cases ki : k=i
  · exact ki.symm ▸ pivot hn free ij
  by_cases kj : k=j
  · rw [kj,swapped]
    exact pivot hn free ((edge_sym q _ _).trans ij)
  have kn : k.val ≠ n := fun h => kf (Fin.ext (h.trans (Nat.mod_eq_of_lt hn).symm))
  have out : rim (edge q) i j k = false := by
    apply Bool.eq_false_iff.mpr
    intro edgeHere
    simp only [rim,Bool.or_eq_true,beq_iff_eq,common pair ij corn] at edgeHere
    tauto
  have h : Layers.star (edge q) n i j k = edge q k := by
    funext p
    by_cases pf : p.val=n
    · have eq : p=vertex n := Fin.ext (pf.trans (Nat.mod_eq_of_lt hn).symm)
      have gone : edge q k p = false := eq.symm ▸ free k
      simp [Layers.star,kn,pf,out,gone]
    · simp [Layers.star,kn,pf,ki,kj]
  rw [hood,hood,h]

theorem growth (hn : n < 22) (free : Vacant q n) (pair : Paired (edge q))
    (ij : edge q i j = true) (corn : Corners (edge q) i j a b)
    (seven : ∀ z, (hood (Layers.star (edge q) n i j) z).card ≤ 7) :
    let G := edge q
    let H := Layers.star G n i j
    fours G + 1 ≤ fours H + isFour G a + isFour G b ∧
    joint G + 1 ≤ joint H + isFour G a + isFour G b := by
  let G := edge q
  let H := Layers.star G n i j
  have point (k : Vertex) :
      (isFour G k + (if k=vertex n then 1 else 0) ≤ isFour H k +
        (if k=a then isFour G a else 0) + (if k=b then isFour G b else 0)) ∧
      (jointFlag G k + (if k=vertex n then 1 else 0) ≤ jointFlag H k +
        (if k=a then isFour G a else 0) + (if k=b then isFour G b else 0)) := by
    by_cases kf : k=vertex n
    · have off : (hood G (vertex n)).card=0 := by
        rw [card_eq_zero]
        ext j
        simp only [hood_mem,G,edge_sym q (vertex n) j,free j]
        simp
      have add : (hood H (vertex n)).card=4 := inserted hn pair ij corn
      subst k
      simp [jointFlag,isFour,sevenFlag,off,add] <;> omega
    by_cases ka : k=a
    · have sm : (hood G a).card+1 ≤ 7 :=
        (Refined.raised hn free corn.2.1 corn.2.2.1).trans (seven _)
      subst k
      have z : sevenFlag G a=0 := if_neg (by omega)
      simp only [if_neg kf,add_zero,jointFlag,z,ite_true,eq_self]
      omega
    by_cases kb : k=b
    · have sm : (hood G b).card+1 ≤ 7 :=
        (Refined.raised hn free corn.2.2.2.1 corn.2.2.2.2).trans (seven _)
      subst k
      have z : sevenFlag G b=0 := if_neg (by omega)
      simp only [if_neg kf,add_zero,jointFlag,z,ite_true,eq_self]
      omega
    have eq : (hood H k).card = (hood G k).card := other hn free pair ij corn k kf ka kb
    simp [kf,ka,kb,jointFlag,isFour,sevenFlag,eq]
  have x := sum_le_sum (s:=univ) fun i _ => (point i).1
  have y := sum_le_sum (s:=univ) fun i _ => (point i).2
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,flags,joint_sum] using And.intro x y

theorem pressure (hn : n < 22) (free : Vacant q n) (pair : Paired (edge q))
    (ij : edge q i j = true) (corn : Corners (edge q) i j a b)
    (seven : ∀ z, (hood (Layers.star (edge q) n i j) z).card ≤ 7)
    (strict : JointLimit 3 (n+1) (Layers.star (edge q) n i j))
    (hh : h ≤ 2) (available : h ≤ sevens (edge q)) :
    fours (edge q) + (n+1+h) ≤ 24 + isFour (edge q) a + isFour (edge q) b := by
  obtain ⟨f,v⟩ := growth hn free pair ij corn seven
  by_cases active : 24 ≤ fours (Layers.star (edge q) n i j)+(n+1)
  · have z := strict active
    unfold joint at v z
    omega
  · omega

end T22.Split.Boost
#print axioms T22.Split.Boost.pressure
