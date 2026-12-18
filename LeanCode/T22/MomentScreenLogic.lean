import T22.MomentScreenRows
import T22.SplitJointRule

/-! The packed classification retains precisely the degree-seven
graphs with at most five vertices of degree four. A separate mask
holds the possible exceptions under the joint bound. -/
noncomputable section
namespace T22.Split.Filter18
open Finset CAP Layers T22.Rank.Labels

set_option maxHeartbeats 2000000

abbrev graphAt (q j : ℕ) := edge (padded 153 q j)
def primary (G : AdjTable) := num G 8 = 0 ∧ fours G < 6
def secondary (G : AdjTable) := num G 8 = 0 ∧ 6 ≤ fours G ∧ joint G < 8
instance (G : AdjTable) : Decidable (primary G) := by unfold primary; infer_instance
instance (G : AdjTable) : Decidable (secondary G) := by unfold secondary; infer_instance

def indicator (P : ℕ → Prop) [DecidablePred P] (j : ℕ) := if P j then 1 else (0:ℕ)
def flags (P : ℕ → Prop) [DecidablePred P] := packSum 153 128 (indicator P)

theorem negated (P : ℕ → Prop) [DecidablePred P] :
    grid - flags P = flags (fun j => ¬P j) := by
  rw [grid,flags,flags,ones_eq _ _ (by decide),packSum_sub]
  · apply packSum_congr
    intro i _
    by_cases h : P i <;> simp [indicator,h]
  · intro i _
    unfold indicator; split <;> decide

theorem both (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    flags P &&& flags Q = flags (fun i => P i ∧ Q i) := by
  have lt (S : ℕ → Prop) [DecidablePred S] (i : ℕ) : indicator S i < 2^153 := by
    unfold indicator; split <;> decide
  rw [flags,flags,flags,packSum_and _ _ _ _ (fun i _ => lt P i) (fun i _ => lt Q i)]
  apply packSum_congr
  intro i _
  by_cases hp : P i <;> by_cases hq : Q i <;> simp [indicator,hp,hq]

theorem ge_is {a : ℕ} (ha : a ≤ 64) {f : ℕ → ℕ} (hf : ∀ j < 128, f j < 64) :
    ge a (packSum 153 128 f) = flags (fun i => a ≤ f i) :=
  ge_eq 128 (by decide) ha hf

theorem high (q : ℕ) :
    ge 1 (mark q 8) = flags (fun i => 1 ≤ num (graphAt q i) 8) := by
  change ge 1 (levels 153 128 q 8) = _
  rw [levels_eq _ _ (by decide) (by decide)]
  exact ge_is (by decide) fun _ _ => (num_le _ _).trans_lt (by decide)

theorem equalities (q : ℕ) {a : ℕ} (ha : a < 64) :
    incidences q a = packSum 153 128 (fun i => same (graphAt q i) a) :=
  by
    change levels 153 128 q a - levels 153 128 q (a+1) = _
    exact equals_eq 128 q (by decide) ha

theorem four (q : ℕ) :
    ge 6 (incidences q 4) = flags (fun i => 6 ≤ fours (graphAt q i)) := by
  rw [equalities _ (by decide)]
  exact ge_is (by decide) fun _ _ => (same_le _ _).trans_lt (by decide)

theorem enough (q : ℕ) :
    ge 8 (incidences q 4 + incidences q 7) = flags (fun i => 8 ≤ joint (graphAt q i)) := by
  rw [equalities _ (by decide),equalities _ (by decide),←packSum_add]
  exact ge_is (by decide) fun _ _ =>
    (Nat.add_le_add (same_le _ _) (same_le _ _)).trans_lt (by decide)

theorem primary_eq (q : ℕ) :
    survivors q = flags (fun j => primary (graphAt q j)) := by
  change (grid - ge 1 (mark q 8)) &&& (grid - ge 6 (incidences q 4)) = _
  rw [high,four,negated,negated,both]
  apply packSum_congr
  intro j _
  simp only [indicator,primary]
  split
  · exact (if_pos (by omega)).symm
  · exact (if_neg (by omega)).symm

theorem secondary_eq (q : ℕ) :
    exceptions q = flags (fun j => secondary (graphAt q j)) := by
  change (grid - ge 1 (mark q 8)) &&& ge 6 (incidences q 4) &&&
    (grid - ge 8 (incidences q 4 + incidences q 7)) = _
  rw [high,four,enough,negated,negated,both,both]
  apply packSum_congr
  intro j _
  simp only [indicator,secondary]
  split
  · exact (if_pos (by omega)).symm
  · exact (if_neg (by omega)).symm

theorem crop_eq (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    crop k (flags P) = packSum 153 (live k) (indicator P) := by
  rw [crop,flags,mask_eq,Nat.and_two_pow_sub_one_eq_mod]
  exact packSum_mod _ _ _ _ (min_le_left _ _) fun _ _ => by unfold indicator; split <;> decide

theorem folded (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    thin (crop k (flags P)) = packSum 1 (live k) (indicator P) := by
  rw [thin,crop_eq]
  exact compact_eq ((min_le_left _ _).trans_lt (by decide)) fun _ _ => by unfold indicator; split <;> decide

theorem thin_iff (k : ℕ) (P : ℕ → Prop) [DecidablePred P] {j : ℕ} (hj : j < live k) :
    (thin (crop k (flags P))).testBit j = true ↔ P j := by
  rw [folded]
  let q := packSum 1 (live k) (indicator P)
  have e : (slot 1 q j).testBit 0 = q.testBit j :=
    by simpa only [one_mul,Nat.add_zero] using slot_test q j (show 0 < 1 by decide)
  change q.testBit j = true ↔ _
  rw [←e,slot_packSum _ _ _ (fun i _ => by unfold indicator; split <;> decide) _ hj]
  by_cases hp : P j <;> simp [indicator,hp]

end T22.Split.Filter18
