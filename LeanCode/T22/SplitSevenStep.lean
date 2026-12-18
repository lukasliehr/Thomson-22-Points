import T22.SplitSevenBank18
import T22.SplitThreeWindow

/-! The direct-only pages retain explicit end indices on both banks.
A smaller theorem is usable without waiting for higher addresses. -/
noncomputable section
namespace T22.Split.Three
open Layers T22.Rank.Labels

variable {a b : Flat} {n k j u v lo mid hi : ℕ}

theorem Slice.grow (p : Slice a (takeRows b u) n lo hi) (e : u ≤ v) :
    Slice a (takeRows b v) n lo hi :=
  fun j jl jh =>
    have h := p j jl jh
    ⟨h.1,h.2.1,fun pair i j x y ij markers m best cap =>
      let ⟨t,ht,hm⟩ := h.2.2 pair i j x y ij markers m best cap
      ⟨t,ht,lift_row hm e⟩⟩

theorem Slice.link (p : Slice a (takeRows b u) n lo mid)
    (r : Slice a (takeRows b v) n mid hi) (e : u ≤ v) :
    Slice a (takeRows b v) n lo hi :=
  (p.grow e).join r

theorem Slice.lower (h : Slice a b n 0 k)
    (hn : n < 22) (next : Visits (n+1) b.list) :
    Visits n (takeRows a k).list :=
  fun _ hx =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hx
    e ▸ fun _ => Plan.go hn _ (Or.inr (h j (Nat.zero_le _) (List.mem_range.mp hj))) next

theorem Visits.prefix_of (h : Visits n a.list) (hu : u ≤ a.size) :
    Visits n (takeRows a u).list :=
  fun g hg =>
    let ⟨j,hj,e⟩ := List.mem_map.mp hg
    h g (List.mem_map.mpr ⟨j,List.mem_range.mpr ((List.mem_range.mp hj).trans_le hu),e⟩)

end T22.Split.Three
namespace T22.Split.Three
open Layers Rank.Labels Drawing

def SaturatedAt (count j : ℕ) := ∃ k < count, sevenAddr k = j

structure Residues (stop lim size count : ℕ) : Prop where
  input : ∀ j, stop ≤ j → j < flat17.size →
    Layers.Budget (edge (flat17.row j)) 18 → Plan 17 (flat17.row j)
  output : ∀ j, 2176 ≤ j → j < lim → ¬ (3104 ≤ j ∧ j < 3136) →
    ¬ Discharged j → ¬ Finished size j → ¬ SaturatedAt count j →
    Layers.Budget (edge (flat18.row j)) 19 → Plan 18 (flat18.row j)

variable {stop lim size count j : ℕ}

theorem SaturatedAt.plan (h : SaturatedAt count j)
    (all : Visits 18 (takeRows seven18 count).list)
    (cap : Layers.Budget (edge (flat18.row j)) 19) : Plan 18 (flat18.row j) :=
  let ⟨k,hk,e⟩ := h
  have eq : (takeRows seven18 count).row k = flat18.row j :=
    (show (takeRows seven18 count).row k = dense18.row (sevenAddr k) from rfl).trans
      (by rw [dense18_eq,e])
  all _ (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,eq⟩) cap

theorem Residues.close (h : Residues stop lim size count)
    (all : Visits 18 (takeRows seven18 count).list) : Residual stop lim size :=
  ⟨h.input,fun j lo hi gap prev other => Classical.byCases (p:=SaturatedAt count j)
    (fun ok => ok.plan all) (h.output j lo hi gap prev other)⟩

end T22.Split.Three
#print axioms T22.Split.Three.Residues.close
