import T22.SplitCap

/-! In a mesh of minimum degree five on at most 22 vertices, some
degree-five vertex has at most one neighbor of degree at least seven.
The borderline count is seventeen fives and five sevens. An edge
between two sevens would cost two incidences. Independent sevens
can occupy at most two positions in a five-cycle. -/
noncomputable section
namespace T22.Split.Layers
open Finset Rank.Labels
open scoped Classical

def tall (G : AdjTable) := (support G).filter fun i => 7 ≤ (hood G i).card

variable {G : AdjTable} {x : Vertex}

theorem tall_disjoint (G : AdjTable) : Disjoint (small G) (tall G) :=
  disjoint_left.mpr fun i s t => by
    have h := (mem_filter.mp s).2
    have u := (mem_filter.mp t).2
    omega

theorem Mesh.balance_seven (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    (∑ i ∈ tall G, (hood G i).card) + 12 = (small G).card + 6 * (tall G).card := by
  have row (i) (hi : i ∈ support G) :
      (hood G i).card + (if (hood G i).card = 5 then 1 else 0) +
      (if 7 ≤ (hood G i).card then 1 else 0)*6 =
      6 + (if 7 ≤ (hood G i).card then (hood G i).card else 0) := by
    have := low i hi
    split_ifs <;> omega
  have eq := sum_congr (s₁:=support G) rfl row
  simp only [sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,sum_boole,Nat.cast_id,
    ← sum_filter] at eq
  unfold tall small
  omega

theorem Mesh.reverse_edges (m : Mesh G) (s t : Finset Vertex) :
    ∑ x ∈ s, (hood G x ∩ t).card = ∑ y ∈ t, (hood G y ∩ s).card := by
  simp only [hood_card]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => congrArg Bool.toNat (m.sym x y)

theorem Mesh.independent_five (m : Mesh G) (d : (hood G x).card = 5)
    (isolated : ∀ i ∈ tall G, (hood G i ∩ tall G).card = 0) :
    (hood G x ∩ tall G).card ≤ 2 := by
  let a := hood G x ∩ tall G
  let b := hood G x \ a
  have sa : a ⊆ hood G x := inter_subset_left
  have sb : b ⊆ hood G x := sdiff_subset
  have hits (i) (hi : i ∈ a) : (hood G i ∩ b).card = 2 := by
    have e : hood G i ∩ b = hood G i ∩ hood G x := by
      ext j
      simp only [b,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun ja =>
        (card_pos.mpr ⟨j,mem_inter.mpr ⟨h.1,(mem_inter.mp ja).2⟩⟩).ne'
          (isolated i (mem_inter.mp hi).2)⟩⟩
    rw [e,m.link_reg (sa hi)]
  have few (j) (hj : j ∈ b) : (hood G j ∩ a).card ≤ 2 :=
    have h : hood G j ∩ a ⊆ hood G j ∩ hood G x :=
      fun k hk => mem_inter.mpr ⟨(mem_inter.mp hk).1,sa (mem_inter.mp hk).2⟩
    (card_le_card h).trans_eq (m.link_reg (sb hj))
  have cnt : a.card*2 ≤ b.card*2 := by
    have h₀ : (∑ i ∈ a, (hood G i ∩ b).card) = a.card * 2 :=
      (sum_congr rfl hits).trans (by simp)
    rw [←h₀,m.reverse_edges]
    exact (sum_le_sum few).trans_eq (by simp)
  have diff : b.card = 5 - a.card := by rw [show b = _ from rfl,card_sdiff_of_subset sa,d]
  have cap := (card_le_card sa).trans_eq d
  change a.card ≤ 2
  omega

theorem Mesh.spare_six (m : Mesh G) (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ x ∈ small G, (hood G x ∩ tall G).card < 2 := by
  by_contra! bad
  let S := small G
  let T := tall G
  have dis : Disjoint S T := tall_disjoint _
  have sub : S ∪ T ⊆ support G :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have len : (support G).card ≤ 22 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have cap := card_le_card sub
  rw [card_union_of_disjoint dis] at cap
  have eq : (∑ i ∈ T, (hood G i).card) + 12 = S.card + 6*T.card :=
    Mesh.balance_seven low weight
  have lo : T.card*7 ≤ ∑ i ∈ T, (hood G i).card :=
    (show T.card*7 = ∑ _ ∈ T, (7:ℕ) by simp).trans_le
      (sum_le_sum fun i hi => (mem_filter.mp hi).2)
  have lower : S.card*2 ≤ ∑ i ∈ S, (hood G i ∩ T).card :=
    (show S.card*2 = ∑ _ ∈ S, (2:ℕ) by simp).trans_le (sum_le_sum bad)
  have upper : (∑ i ∈ S, (hood G i ∩ T).card) ≤ ∑ i ∈ T, (hood G i).card := by
    rw [m.reverse_edges]
    exact sum_le_sum fun i _ => card_le_card inter_subset_left
  have full : S ∪ T = support G :=
    eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint dis];omega)
  have exact_count : (∑ i ∈ S, (hood G i ∩ T).card) + (∑ i ∈ T, (hood G i ∩ T).card)
      = ∑ i ∈ T, (hood G i).card := by
    rw [m.reverse_edges S T,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have e : Disjoint (hood G i ∩ S) (hood G i ∩ T) :=
      dis.mono inter_subset_right inter_subset_right
    have h : hood G i ⊆ support G := fun j hj =>
      m.vertex (m.rev (hood_mem.mp hj))
    rw [←card_union_of_disjoint e,←inter_union_distrib_left,full,inter_eq_left.mpr h]
  obtain ⟨k,hk⟩ := m.degree_even T
  have zero : (∑ i ∈ T, (hood G i ∩ T).card) = 0 := by omega
  have empty : ∀ i ∈ T, (hood G i ∩ T).card = 0 :=
    fun i hi => Nat.eq_zero_of_le_zero ((single_le_sum
      (f:=fun i => (hood G i ∩ T).card) (fun _ _ => Nat.zero_le _) hi).trans_eq zero)
  have small_sum : (∑ i ∈ S, (hood G i ∩ T).card) ≤ S.card*2 :=
    (sum_le_sum (s:=S) (fun i hi =>
      m.independent_five (x:=i) (mem_filter.mp hi).2 empty)).trans_eq (by simp)
  omega

theorem Mesh.six_good (m : Mesh G) (sup : Linked G (support G)) (sep : Separates G)
    (hn : 6 < (support G).card) (low : ∀ i ∈ support G, 5 ≤ (hood G i).card)
    (weight : (∑ i ∈ support G, (hood G i).card) + 12 = 6 * (support G).card) :
    ∃ x y, Mesh.Good G x y ∧ (hood G x).card = 5 ∧ (hood G y).card ≤ 6 :=
  let ⟨u,hu,spare⟩ := m.spare_six low weight
  let ⟨active,eq⟩ := mem_filter.mp hu
  let ⟨v,uv⟩ := m.at_min sup sep hn active eq.le fun i hi => eq.trans_le (low i hi)
  Classical.byContradiction fun h =>
    have all (j) (e : Mesh.Good G u j) : j ∈ hood G u ∩ tall G :=
      mem_inter.mpr ⟨hood_mem.mpr e.1,mem_filter.mpr ⟨m.vertex (m.rev e.1),
        Nat.le_of_not_gt fun hj => h ⟨u,j,e,eq,Nat.le_of_lt_succ hj⟩⟩⟩
    have one : hood G u ∩ tall G = {v} :=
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
#print axioms T22.Split.Layers.Mesh.six_good
