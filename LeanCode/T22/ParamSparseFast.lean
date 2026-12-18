import T22.ParamSparseStart

/-! A directed edge has exactly the two corners in the input. Thus the
twenty-two terms of its orientation sum reduce to minus or plus one.
This holds for every face rotation used by the sign checks. -/
noncomputable section
namespace T22.Price.Chart.Batch.Fast
open CAP CAP.Enum Rank.Labels Strong Finset
open Tri (Weight)
set_option maxHeartbeats 1400000

def Sound (t : Test) := ∀ {w g}, t w g = true → Tri.Valid g w
def Marked (q : ℕ) (d : Detail) := ∀ i j, i < j → edge q i j = true →
    d.input.atFst i j < d.input.atSnd i j ∧
    univ.filter (fun k => face q i j k = true) = {d.input.atFst i j,d.input.atSnd i j}

variable {q : ℕ} {d : Detail} {test : Test} {i j k : Vertex}

theorem graph (p : Nonedge.Input.valid q d.input = true) : q < 2^234 :=
  (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp p).1).1).1).trans_eq (Nat.one_shiftLeft _)

theorem tests (e : allPairs (rig test q d) = true) (lt : j < k) (he : edge q j k = true) :
    hits q j k = 2 ∧ examine test q d (d.input.atFst j k) j k = true ∧
      examine test q d (d.input.atSnd j k) j k = true := by
  have hr := allPairs_sound e j k
  have h : (Nat.blt j.val k.val && edge q j k) = true :=
    Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr lt,he⟩
  rw [rig,if_pos h] at hr
  simpa only [Bool.and_eq_true,Nat.beq_eq,and_assoc] using hr

theorem marked (p : Nonedge.Input.valid q d.input = true) (e : allPairs (rig test q d) = true) :
    Marked q d := by
  intro i j hij he
  obtain ⟨lt,ha,hb,_⟩ := Nonedge.Input.points p i j hij he
  have ht := (tests e hij he).1
  simp only [hits,Quick.neighbors,Rank.Direct.Wide.neigh_eq (graph p),
    Rank.Direct.Fast.common_eq'] at ht
  have eq : univ.filter (fun k => face q i j k = true) = Rank.neighbors q i ∩ Rank.neighbors q j := by
    ext k
    simp [face,he,Rank.neighbors]
  have hs : ({d.input.atFst i j,d.input.atSnd i j} : Finset Vertex) ⊆
      univ.filter (fun k => face q i j k = true) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,ha⟩) (singleton_subset_iff.mpr
      (mem_filter.mpr ⟨mem_univ _,hb⟩))
  exact ⟨lt,(eq_of_subset_of_card_le hs (by rw [eq,Rank.common_card,ht]; simp [lt.ne])).symm⟩

theorem corners (h : Marked q d) (lt : i < j) (hf : face q i j k = true) :
    k = d.input.atFst i j ∨ k = d.input.atSnd i j := by
  have hm : k ∈ univ.filter (fun l => face q i j l = true) := mem_filter.mpr ⟨mem_univ _,hf⟩
  rw [(h i j lt (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1).2] at hm
  simpa only [mem_insert,mem_singleton] using hm

theorem code_eq (h : Marked q d) (lt : i < j) (hf : face q i j k = true) :
    sign d i j k = Detail.code q i j k := by
  have h₀ := h i j lt (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  have a := h₀.1
  rw [Detail.code,Rank.total_eq,←sum_filter,h₀.2,sum_pair a.ne]
  rcases corners h lt hf with rfl|rfl <;> simp [sign,a,a.asymm,a.ne.symm]

theorem oriented_eq (h : Marked q d) (lt : i < j) (hf : face q i j k = true) (a r : Bool) :
    oriented d i j k a r = d.directedPart q i j k a r := by
  simp only [oriented,Detail.directedPart,Detail.fixed,Detail.weights,code_eq h lt hf]

theorem part_eq (h : Marked q d) (hf : face q i j k = true) (a r : Bool) :
    part d i j k a r = d.part q i j k a r := by
  have ne := different (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact by rw [part,Detail.part,if_pos lt,if_pos lt,oriented_eq h lt hf]
  · exact by rw [part,Detail.part,if_neg lt.asymm,if_neg lt.asymm,oriented_eq h lt (reverse_face hf)]

theorem weight_eq (h : Marked q d) (hf : face q i j k = true) (w : Bool) :
    weight d i j k w = d.weight q i j k w := by
  have hu := (cyclic_face _ _ _ _).symm.trans hf
  have hv := (cyclic_face _ _ _ _).symm.trans hu
  rw [weight,Detail.weight,part_eq h hf,part_eq h hu,part_eq h hv]

theorem tested (ok : Sound test) (p : Nonedge.Input.valid q d.input = true)
    (e : allPairs (rig test q d) = true) : Ordered d q := by
  have h := marked p e
  intro i j k lt hf w hw hx
  have hj := tests e lt (Bool.and_eq_true_iff.mp hf).2
  have hc : examine test q d i j k = true := by
    rcases corners h lt ((cyclic_face _ _ _ _).symm.trans hf) with eq|eq
    · exact eq.symm ▸ hj.2.1
    · exact eq.symm ▸ hj.2.2
  rw [← weight_eq h hf]
  apply ok
  simp only [examine,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    Speed.degree_eq (graph p),Nat.beq_eq] at hc
  cases w
  · exact hc.1.resolve_left (fun x => Bool.false_ne_true (x.symm.trans (Nat.blt_eq.mpr (hx rfl))))
  · exact hc.2.resolve_left (fun x => x.elim (hw rfl).1 (hw rfl).2)

theorem closed {address : ℕ} (hc : Fit.Accurate) (ok : Sound test)
    (hp : d.valid q address = true) (e : allPairs (rig test q d) = true) :
    Cell.Closed q Cell.start :=
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hp).1).1).2
  complete hc hp (tested ok h e)

end T22.Price.Chart.Batch.Fast
#print axioms T22.Price.Chart.Batch.Fast.tested
