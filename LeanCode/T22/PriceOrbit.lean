import T22.PriceStages

/-! On weak row 10157, remove the first occupied orbit, not an entire
orbit of insertions. The four groups are indexed by the reference
representatives (0,5), (1,14), (0,2), (1,20). -/
noncomputable section
namespace T22.Price.Stages
open Finset Rank.Labels Census
open scoped RealInnerProductSpace Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

def orbit (i j : Vertex) : Fin 4 :=
  ⟨CAP.slot 2 0x228800000008c058000000330030000008c4009000008130018000000cc0030000903100080001004800b000200220008000c00880050002002200200014008800c00080022002000300088014000a002000800030000c0c00009003102000018004c200000300330000000900c60000001b01200000000a28 (22*i.val+j.val),CAP.slot_lt _ _ _⟩

def target : Fin 4 → Vertex × Vertex := ![(0, 5), (1, 14), (0, 2), (1, 20)]

theorem ref_label : Census.weak.row 10157 = refCode := by decide +kernel
theorem representatives : ∀ k, let e := target k
    edge refCode (refPerm e.1) (refPerm e.2) = true ∧
      orbit (refPerm e.1) (refPerm e.2) = k := by decide +kernel

def Occupied (Y : Config) (k : Fin 4) :=
  ∃ i j, edge refCode i j = true ∧ ⟪Y i,Y j⟫ < 0.475 ∧ orbit i j = k

def First (k : Fin 4) (Y : Config) :=
  Occupied Y k ∧ ∀ j < k, ¬Occupied Y j

theorem first_orbit {Y : Config} (hn : ¬ Full Y refCode) : ∃ k, First k Y :=
  let hits := univ.filter (Occupied Y)
  have h : hits.Nonempty := Classical.byContradiction fun h =>
    hn fun i j e => le_of_not_gt fun a =>
      h ⟨orbit i j, mem_filter.mpr ⟨mem_univ _,i,j,e,a,rfl⟩⟩
  ⟨hits.min' h, (mem_filter.mp (hits.min'_mem h)).2, fun j e a =>
    e.not_ge (hits.min'_le j (mem_filter.mpr ⟨mem_univ _,a⟩))⟩

theorem cases {n : ℕ} (hn : n < Census.weak.size) (hs : after_slices.testBit n = true)
    (hd : ∀ r, Census.weak.row n ≠ Census.weak.row (index r)) :
    n = 10157 ∨ ∃ r, (n,r) ∈ remaining :=
  have h := (CAP.Enum.allBelow_iff _ _).mp checked n hn
  have he : ∀ r, index r ≠ n := fun r e => hd r (congrArg Census.weak.row e.symm)
  by
    simp only [covered,hs,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true,
      beq_iff_eq] at h
    exact (h.resolve_right (fun ⟨r,_,e⟩ => he r e)).imp id
      (fun ⟨x,hx,e⟩ => ⟨x.2, (show x = (n,x.2) from Prod.ext e rfl) ▸ hx⟩)

end T22.Price.Stages
