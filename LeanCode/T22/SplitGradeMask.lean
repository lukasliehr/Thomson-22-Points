import T22.SplitMarkedFilter
import T22.SplitRestrict

/-! Re-encode a hypothetical child only in a proof of impossibility.
The checker can discard it without computing its routed graph word.
The graph6 argument is the Boolean version of FaceEncoding. -/
noncomputable section
namespace T22.Split.Refined
open Finset Layers T22.Rank.Labels
open scoped Classical

private def bits : List ℕ → ℕ
  | [] => 0
  | i::is => 2^i ||| bits is

private theorem bit_mem (k : ℕ) (L : List ℕ) : (bits L).testBit k = true ↔ k ∈ L := by
  induction L with
  | nil => simp [bits]
  | cons i is ih => simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons,eq_comm (a := i) (b := k)]

private def base (j : Vertex) := j.val * (j.val-1) / 2
private def pos (i j : Vertex) := 233 - (i.val + base j)

set_option maxHeartbeats 1200000 in
private theorem rows : ∀ j k : Vertex, base j + j.val ≤ 231 ∧
    (j < k → base j + j.val ≤ base k) := by decide +kernel

private theorem distinct {i j a b : Vertex} (ij : i < j) (ab : a < b)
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

private theorem bit_edge (q : ℕ) {i j : Vertex} (ij : i < j) :
    Rank.Labels.edge q i j = true ↔ q.testBit (pos i j) = true := by
  simp only [Rank.Labels.edge,Nat.blt_eq,show i.val < j.val from ij,if_true]
  simp only [Rank.Labels.upper,Nat.beq_eq]
  change 1 &&& (q >>> pos i j) = 1 ↔ (1 &&& (q >>> pos i j) != 0) = true
  simp [Nat.mod_two_bne_zero]

private def pairs (T : AdjTable) : Finset (Vertex × Vertex) :=
  univ.filter fun p => p.1 < p.2 ∧ T p.1 p.2 = true

def code (T : AdjTable) := bits (((pairs T).image fun p => pos p.1 p.2).toList)

private theorem sorted {T : AdjTable} {i j : Vertex} (ij : i < j) :
    Rank.Labels.edge (code T) i j = true ↔ T i j = true :=
  (bit_edge _ ij).trans <| (bit_mem _ _).trans <| mem_toList.trans <| mem_image.trans
    ⟨fun ⟨p,hp,eq⟩ =>
       have hx := (mem_filter.mp hp).2
       have e : p = (i,j) := distinct hx.1 ij eq
       (show T (i,j).1 (i,j).2 = true from e ▸ hx.2),
     fun h => ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ij,h⟩,rfl⟩⟩


theorem represented {H : AdjTable} (diag : ∀ i, H i i = false)
    (sym : ∀ i j, H i j = H j i) : edge (code H) = H := by
  funext i j
  rcases lt_trichotomy i j with l|e|g
  · exact Bool.eq_iff_iff.mpr (sorted l)
  · simp [e,diag,edge]
  · rw [edge_sym,sym i j]
    exact Bool.eq_iff_iff.mpr (sorted g)

variable {n q : ℕ} {i j : Vertex}

theorem graph_star (free : Vacant q n) (hn : n < 22) (ij : edge q i j = true) :
    edge (code (Layers.star (edge q) n i j)) = Layers.star (edge q) n i j := by
  apply represented
  · intro k
    by_cases e : k.val = n
    · have ek : k = vertex n := Fin.ext (e.trans (Nat.mod_eq_of_lt hn).symm)
      have off := Sharing.away free ij
      simp [Layers.star,rim,ek,off.1.symm,off.2.symm,free i,show (vertex n).val=n from Nat.mod_eq_of_lt hn]
    · simp [Layers.star,e,edge]
  · intro a b
    unfold Layers.star
    rw [edge_sym q a b, Bool.or_comm ((a == i) && (b == j))]
    by_cases ha : a.val=n
    · by_cases hb : b.val=n
      · rw [show a=b from Fin.ext (ha.trans hb.symm)]
      · simp [ha,hb]
    · simp [ha]

def EligibleTarget (n : ℕ) (dst : Flat) (g : Graph) : Prop :=
  g ∈ dst.list ∨ ¬ Restrict.Bounds 3 0 n (edge g)

theorem lowerSeven {H : AdjTable} (cap : Restrict.Bounds 3 0 n H) :
    ∀ i, (hood H i).card ≤ 7 := by
  intro i
  have hi := cap.budget.1 i
  have top := cap.tall
  by_contra! h
  have e : 0 < eights H := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  omega

theorem impossible {dst : Flat} (free : Vacant q n) (hn : n < 22) (ij : edge q i j = true)
    (h : ¬ ∀ k, (hood (Layers.star (edge q) n i j) k).card ≤ 7) :
    ∃ t, Same (Layers.star (edge q) n i j) (edge t) ∧ EligibleTarget (n+1) dst t :=
  let g := Layers.star (edge q) n i j
  have eq : edge (code g) = g := graph_star free hn ij
  ⟨code g,⟨Equiv.refl _,by rw [eq];exact fun _ _ => rfl⟩,Or.inr fun cap =>
    h (lowerSeven (eq ▸ cap : Restrict.Bounds 3 0 (n+1) g))⟩

end T22.Split.Refined
#print axioms T22.Split.Refined.impossible
