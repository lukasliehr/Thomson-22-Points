import T22.FaceMesh

/-! Existence of a graph6 integer for each symmetric irreflexive atlas. -/
noncomputable section
open Finset
open scoped Classical
namespace T22.Drawing

private def bits : List ℕ → ℕ
  | [] => 0
  | i::is => 2^i ||| bits is

private theorem bit_mem (k : ℕ) (L : List ℕ) : (bits L).testBit k = true ↔ k ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons i is ih => simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := i) (b := k)]

private def base (j : Label) := j.val * (j.val-1) / 2
private def pos (i j : Label) := 233 - (i.val + base j)

set_option maxHeartbeats 1200000 in
private theorem rows : ∀ j k : Label, base j + j.val ≤ 231 ∧
    (j < k → base j + j.val ≤ base k) := by decide +kernel

private theorem distinct {i j a b : Label} (ij : i < j) (ab : a < b)
    (eq : pos i j = pos a b) : (i,j) = (a,b) :=
  have e : 233 - (i.val + base j) = 233 - (a.val + base b) := eq
  have hx := rows j b
  have hy := rows b j
  have hi : i.val < j.val := ij
  have ha : a.val < b.val := ab
  have hj : j = b := le_antisymm
    (le_of_not_gt fun lt => by have hh := hy.2 lt; omega)
    (le_of_not_gt fun lt => by have hh := hx.2 lt; omega)
  have he := congrArg base hj
  Prod.ext (show i = a from Fin.ext (by omega)) hj

private theorem bit_edge (q : ℕ) {i j : Label} (ij : i < j) :
    Rank.Labels.edge q i j = true ↔ q.testBit (pos i j) = true := by
  simp only [Rank.Labels.edge,Nat.blt_eq,show i.val < j.val from ij,if_true]
  simp only [Rank.Labels.upper,Nat.beq_eq]
  change 1 &&& (q >>> pos i j) = 1 ↔ (1 &&& (q >>> pos i j) != 0) = true
  simp [Nat.mod_two_bne_zero]

private def pairs (T : Atlas) : Finset (Label × Label) :=
  univ.filter fun p => p.1 < p.2 ∧ T.edge p.1 p.2

def code (T : Atlas) := bits (((pairs T).image fun p => pos p.1 p.2).toList)

private theorem sorted {T : Atlas} {i j : Label} (ij : i < j) :
    Rank.Labels.edge (code T) i j = true ↔ T.edge i j :=
  (bit_edge _ ij).trans <| (bit_mem _ _).trans <| mem_toList.trans <| mem_image.trans
    ⟨fun ⟨p,hp,eq⟩ =>
       have hx := (mem_filter.mp hp).2
       have e : p = (i,j) := distinct hx.1 ij eq
       (show T.edge (i,j).1 (i,j).2 from e ▸ hx.2),
     fun h => ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij,h⟩,rfl⟩⟩

theorem encodes_code {T : Atlas} (ht : T.Regular) : Encodes T (code T) :=
  fun i j => (lt_trichotomy i j).elim
    (fun h => sorted h)
    (fun h => h.elim
      (fun e => iff_of_false (by simp [e,Rank.edge_diag]) (fun f => ht.ne f e))
      (fun hj => (congrArg (· = true) (Rank.edge_swap _ i j)).to_iff.trans
        ((sorted hj).trans ⟨ht.rev,ht.rev⟩)))

end T22.Drawing
