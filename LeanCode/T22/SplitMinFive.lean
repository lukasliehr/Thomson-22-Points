import T22.SplitSpokeFive

/-! The minimum-degree five case in at most 22 vertices. Counting
incidences between vertices of valence five and at least eight forces
one vertex of valence five adjacent to at most one large vertex. -/
noncomputable section
namespace T22.Split.Layers
open T22.Rank.Labels Finset
open scoped Classical

variable {G : AdjTable} {x : Vertex}

def small (G : AdjTable) := (support G).filter fun i => (hood G i).card = 5
def big (G : AdjTable) := (support G).filter fun i => (hood G i).card = 8

theorem enough_fives (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    (big G).card * 8 < (small G).card * 2 :=
  have row (i) (hi : i ∈ support G) :
      22 + (if (hood G i).card = 8 then 1 else 0) * 8 ≤
        (hood G i).card * 4 + (if (hood G i).card = 5 then 1 else 0) * 2 :=
    by have := low i hi; split_ifs <;> omega
  have estimate : (support G).card * 22 + (big G).card * 8 ≤
      (∑ i ∈ support G, (hood G i).card) * 4 + (small G).card * 2 :=
    by simpa only [sum_add_distrib,sum_const,smul_eq_mul,←sum_mul,sum_boole,Nat.cast_id,small,big]
      using sum_le_sum row
  have card : (support G).card ≤ 22 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  by omega

theorem Mesh.few (m : Mesh G) (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ x ∈ small G, (hood G x ∩ big G).card < 2 :=
  Classical.byContradiction fun hn =>
    have a : (small G).card * 2 ≤ ∑ x ∈ small G, (hood G x ∩ big G).card :=
      (show (small G).card * 2 = ∑ _ ∈ small G, (2:ℕ) from by simp).trans_le
        (sum_le_sum fun i hi => le_of_not_gt fun h => hn ⟨i,hi,h⟩)
    have b : (∑ x ∈ small G, (hood G x ∩ big G).card) =
        ∑ y ∈ big G, (hood G y ∩ small G).card := by
      simp only [hood_card]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => congrArg Bool.toNat (m.sym x y)
    have c : ∑ y ∈ big G, (hood G y ∩ small G).card ≤ (big G).card * 8 :=
      (sum_le_sum (s := big G) (fun i hi => show (hood G i ∩ small G).card ≤ 8 from
        (card_le_card inter_subset_left).trans_eq (mem_filter.mp hi).2)).trans_eq (by simp)
    (enough_fives low weight).not_ge ((a.trans_eq b).trans c)

theorem Mesh.small_good (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (high : ∀ i, (hood G i).card ≤ 8)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ x y, Mesh.Good G x y ∧ (hood G x).card = 5 ∧ (hood G y).card ≤ 7 :=
  let ⟨u,hu,spare⟩ := m.few low weight
  let ⟨active,eq⟩ := mem_filter.mp hu
  let ⟨v,uv⟩ := m.at_min sup sep hn active eq.le fun i hi => eq.trans_le (low i hi)
  Classical.byContradiction fun h =>
    have all (j) (e : Mesh.Good G u j) : j ∈ hood G u ∩ big G :=
      mem_inter.mpr ⟨hood_mem.mpr e.1,mem_filter.mpr ⟨m.vertex (m.rev e.1),
        le_antisymm (high j) (Nat.le_of_not_gt fun hj => h ⟨u,j,e,eq,Nat.le_of_lt_succ hj⟩)⟩⟩
    have one : hood G u ∩ big G = {v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (all v uv))
        (by rw [card_singleton]; omega)).symm
    have uniq (j) (e : Mesh.Good G u j) : j = v :=
      mem_singleton.mp (one ▸ all j e)
    have sub : hood G u ⊆ insert v (hood G u ∩ hood G v) :=
      fun j hj => mem_insert.mpr (if e : Mesh.Good G u j then Or.inl (uniq _ e)
        else
          let ⟨z,t,zg⟩ := m.five_near sup sep eq.le low (hood_mem.mp hj) e
          Or.inr (mem_inter.mpr ⟨hj,hood_mem.mpr (m.rev (uniq z zg ▸ t))⟩))
    have estimate := (card_le_card sub).trans (card_insert_le _ _)
    by rw [m.adj _ _ uv.1,eq] at estimate; omega

end T22.Split.Layers
