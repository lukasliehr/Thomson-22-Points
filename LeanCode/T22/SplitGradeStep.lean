import T22.SplitLoadBank18
import T22.SplitGradePage

/-! The direct-only pages retain explicit end indices on both banks.
A smaller theorem is usable without waiting for higher addresses. -/
noncomputable section
namespace T22.Split.Refined
open Layers T22.Rank.Labels

variable {a b : Flat} {n k j u v lo mid hi : ℕ}

theorem Slice.grow (p : Slice a (takeRows b u) n lo hi) (e : u ≤ v) :
    Slice a (takeRows b v) n lo hi :=
  fun j jl jh =>
    have h := p j jl jh
    ⟨h.1,h.2.1,fun pair i j x y ij markers m best cap =>
      let ⟨t,ht,hm⟩ := h.2.2 pair i j x y ij markers m best cap
      ⟨t,ht,hm.imp_left (fun a => lift_row a e)⟩⟩

theorem Slice.link (p : Slice a (takeRows b u) n lo mid)
    (r : Slice a (takeRows b v) n mid hi) (e : u ≤ v) :
    Slice a (takeRows b v) n lo hi :=
  (p.grow e).join r

theorem Slice.lower (h : Slice a b n 0 k)
    (hn : n < 22) (next : Restrict.Visits 3 0 (n+1) b.list) :
    Restrict.Visits 3 0 n (takeRows a k).list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ fun _ => Restrict.Tree.go hn _ (Or.inr (h j (Nat.zero_le _) (List.mem_range.mp hj)))
       (fun t hit cap => next t (hit.resolve_right (fun no => no cap)) cap)

theorem shortened (h : Restrict.Visits 3 0 n a.list) (hu : u ≤ a.size) :
    Restrict.Visits 3 0 n (takeRows a u).list :=
  fun g hg =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hg
    h g (List.mem_map.mpr ⟨j,List.mem_range.mpr ((List.mem_range.mp hj).trans_le hu),e⟩)

end T22.Split.Refined
namespace T22.Split.Refined
open Layers Rank.Labels Drawing

def Handled (count j : ℕ) := ∃ k < count, loadAddr k = j

structure Unreached (stop lim size prior count : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Restrict.Bounds 3 0 17 (edge (flat17.row j)) → Restrict.Tree 3 0 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j → ¬ Three.SaturatedAt prior j → ¬ Three.Dormant j → ¬ Handled count j →
    Restrict.Bounds 3 0 18 (edge (flat18.row j)) → Restrict.Tree 3 0 18 (flat18.row j)

variable {stop lim size prior count j : ℕ}

theorem Handled.plan (h : Handled count j)
    (all : Restrict.Visits 3 0 18 (takeRows load18 count).list)
    (cap : Restrict.Bounds 3 0 18 (edge (flat18.row j))) : Restrict.Tree 3 0 18 (flat18.row j) :=
  let ⟨k,hk,e⟩ := h
  have eq : (takeRows load18 count).row k = flat18.row j :=
    (show (takeRows load18 count).row k = dense18.row (loadAddr k) from rfl).trans
      (by rw [dense18_eq,e])
  all _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,eq⟩) cap

theorem Unreached.close (h : Unreached stop lim size prior count)
    (all : Restrict.Visits 3 0 18 (takeRows load18 count).list) : Restrict.Remaining 3 0 stop lim size prior :=
  ⟨h.input,fun j lo hi gap prev other done empty => Classical.byCases (p:=Handled count j)
    (fun ok => ok.plan all) (h.output j lo hi gap prev other done empty)⟩

end T22.Split.Refined
#print axioms T22.Split.Refined.Unreached.close
