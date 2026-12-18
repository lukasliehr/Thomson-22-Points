import T22.FaceSigned
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Enumerate the nine spokes of a hypothetical degree-nine vertex in
the order induced by the certified rotation. -/
noncomputable section
open Finset Equiv
open scoped Classical
namespace T22.Drawing.Filter
variable {T : Atlas} {q : ℕ} {k : Label}

abbrev I := Fin 9

structure Wheel (T : Atlas) (k : Label) where
  f : I → Label
  injective : Function.Injective f
  sector (i : I) : T.Tri k (f (i+1)) (f i)
  covers (j) : T.edge k j → ∃ i, f i = j

theorem wheel (he : Eligible T q) (h : T.degree k = 9) : Nonempty (Wheel T k) :=
  let E := T.nbr k
  let p : ↥E → ↥E := fun x => ⟨T.turn x k,Atlas.mem_nbr.mpr
    (he.sphere.post (he.sphere.rev (Atlas.mem_nbr.mp x.property)))⟩
  have hinj : Function.Injective p := fun x y eq => Subtype.ext
    (he.sphere.inj (he.sphere.rev (Atlas.mem_nbr.mp x.property))
      (he.sphere.rev (Atlas.mem_nbr.mp y.property)) (congrArg Subtype.val eq))
  let g : Perm ↥E := Equiv.ofBijective p ⟨hinj,(Finite.injective_iff_surjective (f:=p)).mp hinj⟩
  have cycle (a b : ↥E) : g.SameCycle a b :=
    have inv : ∀ x, T.edge x k → (∃ u : ↥E, u.val = x ∧ g.SameCycle a u) →
        ∃ v : ↥E, v.val = T.turn x k ∧ g.SameCycle a v :=
      fun _ _ ⟨u,eq,hu⟩ => ⟨g u,congrArg (fun j => T.turn j k) eq,hu.apply_right⟩
    have ⟨u,eq,hu⟩ := he.sphere.cycle k (fun x => ∃ u : ↥E, u.val = x ∧ g.SameCycle a u)
      inv a (he.sphere.rev (Atlas.mem_nbr.mp a.property)) ⟨a,rfl,.rfl⟩ b
      (he.sphere.rev (Atlas.mem_nbr.mp b.property))
    (show u = b from Subtype.ext eq) ▸ hu
  have cyc : g.IsCycleOn (↑(univ : Finset ↥E)) :=
    ⟨by simpa only [coe_univ] using g.bijective.bijOn_univ,fun _ _ _ _ => cycle _ _⟩
  have size : (univ : Finset ↥E).card = 9 :=
    (card_univ.trans (Fintype.card_coe _)).trans h
  have ⟨a,ha⟩ := card_pos.mp ((by decide : 0 < 9).trans_eq size.symm)
  let f := fun i : I => (g^i.val) a
  have hf (i : I) : f (i+1) = g (f i) :=
    have hb : (g^(i+1 : I).val) a = (g^(i.val+1)) a :=
      (cyc.pow_apply_eq_pow_apply ha).mpr (by rw [size];exact
        (by decide : ∀ i : I, (i+1:I).val ≡ i.val+1 [MOD 9]) i)
    hb.trans (by rw [pow_succ'];rfl)
  have hin : Function.Injective f :=
    fun i j e =>
      have hm : i.val ≡ j.val [MOD 9] :=
        Eq.mp (congrArg (fun m => Nat.ModEq m i.val j.val) size) ((cyc.pow_apply_eq_pow_apply ha).mp e)
      Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hm)
  have tri (i : I) : T.Tri k (f (i+1)) (f i) :=
    have ⟨u,t⟩ := he.tri _ _ (he.sphere.rev (Atlas.mem_nbr.mp (f i).property))
    have eq : (f (i+1)).val = u := (congrArg Subtype.val (hf i)).trans t.a.next
    eq.symm ▸ t.rot
  ⟨⟨fun i => (f i).val,fun _ _ h => hin (Subtype.ext h),tri,fun j hj =>
    have ⟨n,hn,e⟩ := cyc.exists_pow_eq ha (mem_univ (⟨j,Atlas.mem_nbr.mpr hj⟩ : ↥E))
    ⟨⟨n,hn.trans_eq size⟩,congrArg Subtype.val e⟩⟩⟩

end T22.Drawing.Filter
