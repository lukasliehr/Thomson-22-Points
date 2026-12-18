import T22.FaceGap

/-! Every boundary edge has exactly one common neighbor on either
side. A minimal side cannot have opposite corners attached to one
interior vertex. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


namespace Side

theorem near (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) :
    ∃ i ∈ A, G x i = true ∧ G y i = true := by
  let C := hood G x ∩ A
  have lk := s.m.erase_linked (s.m.link x) (fun _ e => s.m.link_reg e)
    (hood_mem.mpr (s.m.rev q.d))
  have ay : y ∈ (hood G x).erase w := mem_erase.mpr ⟨q.yw,hood_mem.mpr q.a⟩
  have out {v} (vA : v ∈ A) : v ≠ w ∧ v ≠ y :=
    ⟨fun e => h.away vA (by simp [four,e]),fun e => h.away vA (by simp [four,e])⟩
  have sub : C ⊆ ((hood G x).erase w).erase y := fun v hv =>
    let ⟨a,b⟩ := out (mem_inter.mp hv).2
    mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,(mem_inter.mp hv).1⟩⟩
  have nz : C.Nonempty :=
    let ⟨v,av,xv⟩ := h.touch s (q.ring s.m) (q.conn s.m) (by simp [four] : x ∈ four x y z w)
    ⟨v,mem_inter.mpr ⟨hood_mem.mpr xv,av⟩⟩
  have cl : ClosedOn G (((hood G x).erase w).erase y) (· ∈ C) := by
    intro a b _ hb ab ah
    obtain ⟨by',u⟩ := mem_erase.mp hb
    obtain ⟨bw,bx⟩ := mem_erase.mp u
    have bs : b ∉ four x y z w := fun r => by
      have p := mem_inter.mpr ⟨bx,r⟩
      rw [q.inside s.m,mem_insert,mem_singleton] at p
      exact bw (p.resolve_left by')
    exact mem_inter.mpr ⟨bx,h.contain s.m (mem_inter.mp ah).2 ab bs⟩
  obtain ⟨v,hv,yv⟩ := s.m.touch lk ay sub nz cl
  exact ⟨v,(mem_inter.mp hv).2,hood_mem.mp (mem_inter.mp hv).1,yv⟩

theorem unique (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A)
    (ia : i ∈ A) (ja : j ∈ A) (xi : G x i = true) (yi : G y i = true)
    (xj : G x j = true) (yj : G y j = true) : i = j := by
  obtain ⟨u,hu,xu,yu⟩ := (h.complement s.m).near s q
  have ne : i ≠ u := fun e => (mem_sdiff.mp hu).2 (e ▸ ia)
  have p := mem_inter.mpr ⟨hood_mem.mpr xj,hood_mem.mpr yj⟩
  rw [s.m.extension q.a xi yi xu yu ne,mem_insert,mem_singleton] at p
  exact (p.resolve_right (fun e => (mem_sdiff.mp hu).2 (e ▸ ja))).symm

theorem perimeter (s : Surface G) (q : Square G x y z w) :
    four x y z w ⊆ support G := by
  intro k hk
  simp only [four,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact s.m.vertex q.a
  · exact s.m.vertex q.b
  · exact s.m.vertex q.c
  · exact s.m.vertex q.d

theorem no_hub (s : Surface G) (q : Square G x y z w)
    (xi : G x i = true) (yi : G y i = true) (zi : G z i = true) (wi : G w i = true) : False := by
  have t := s.low i (s.m.vertex (s.m.rev xi))
  rw [center_four s.m q xi yi zi wi,q.size s.m] at t
  omega

end Side

def Minimal (G : AdjTable) (S A : Finset Vertex) :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b c d⦄, Square G a b c d → c ∉ S ∪ A

namespace Minimal

theorem opposite (s : Surface G) (q : Square G x y z w)
    (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)
    (ia : i ∈ A) (xi : G x i = true) (zi : G z i = true) : False := by
  have diff (j) (e : j ∈ four x y z w) : i ≠ j := fun eq => h.away ia (eq.symm ▸ e)
  have yi : G y i = true :=
    Bool.eq_true_of_not_eq_false fun n =>
      m ia (show Square G i x y z from
        ⟨s.m.rev xi,q.a,q.b,zi,(s.m.sym _ _).trans n,q.ac,diff _ (by simp [four]),q.xz⟩)
          (by simp [four])
  have wi : G w i = true :=
    Bool.eq_true_of_not_eq_false fun n =>
      m ia (show Square G i z w x from
        ⟨s.m.rev zi,q.c,q.d,xi,(s.m.sym _ _).trans n,(s.m.sym _ _).trans q.ac,
          diff _ (by simp [four]),q.xz.symm⟩) (by simp [four])
  exact Side.no_hub s q xi yi zi wi

theorem opposite' (s : Surface G) (q : Square G x y z w)
    (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)
    (ia : i ∈ A) (yi : G y i = true) (wi : G w i = true) : False :=
  opposite s (q.rot s.m) (q.rotate_set ▸ h) (q.rotate_set ▸ m) ia yi wi

end Minimal
end T22.Split.Layers
