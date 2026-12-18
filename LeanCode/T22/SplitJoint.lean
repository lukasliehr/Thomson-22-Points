import T22.SplitGradePage

/-! Joint control of degree-four and degree-seven vertices in the
completed mesh. In a contraction at a four, the retained endpoint
inherits the other degree. A marker of old degree five becomes a four.
A marker of old degree seven ceases to be a seven. -/
noncomputable section
namespace T22.Split.Layers
open Finset Rank.Labels

def sixFlag (G : AdjTable) (i : Vertex) := if (hood G i).card=6 then 1 else (0:ℕ)
def sevenFlag (G : AdjTable) (i : Vertex) := if (hood G i).card=7 then 1 else (0:ℕ)
def jointFlag (G : AdjTable) (i : Vertex) := isFour G i + sevenFlag G i
def sevens (G : AdjTable) := (univ.filter fun i => (hood G i).card=7).card
def joint (G : AdjTable) := fours G + sevens G
def potential (G : AdjTable) := joint G + if fours G = 0 then 2 else 0

theorem joint_sum (G : AdjTable) : ∑ i, jointFlag G i = joint G := by
  simp only [jointFlag,sum_add_distrib,flags,joint,sevenFlag,sevens,sum_boole,Nat.cast_id]

theorem joint_flag_le (G : AdjTable) (i : Vertex) : jointFlag G i ≤ 1 := by
  unfold jointFlag isFour sevenFlag
  split_ifs <;> omega

theorem four_flag_le (G : AdjTable) (i : Vertex) : isFour G i ≤ 1 :=
  by unfold isFour;split <;> decide

theorem four_flag_total (G : AdjTable) (i : Vertex) : isFour G i ≤ fours G :=
  (single_le_sum (f:=isFour G) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (flags G)

variable {G : AdjTable} {x y a b : Vertex}
namespace Contractible
variable (h : Contractible G x y a b)
include h

theorem joint_change (cap : ∀ i, (hood G i).card ≤ 7) :
    joint (merge G x y) + jointFlag G x + jointFlag G y +
      sixFlag (merge G x y) a + sixFlag (merge G x y) b ≤
    joint G + jointFlag (merge G x y) x +
      isFour (merge G x y) a + isFour (merge G x y) b := by
  let P := merge G x y
  have hx := h.marker (.inl rfl : a=a ∨ a=b)
  have hy := h.marker (.inr rfl : b=a ∨ b=b)
  have mark (i : Vertex) (m : i=a ∨ i=b) :
      jointFlag P i + sixFlag P i ≤ jointFlag G i + isFour P i := by
    have row : (hood G i).card = (hood P i).card + 1 := h.common_val m
    have top := cap i
    unfold jointFlag isFour sevenFlag sixFlag
    split_ifs <;> omega
  have pt (i : Vertex) :
      jointFlag P i + (if i=x then jointFlag G x else 0) + (if i=y then jointFlag G y else 0) +
        (if i=a then sixFlag P a else 0) + (if i=b then sixFlag P b else 0) ≤
      jointFlag G i + (if i=x then jointFlag P x else 0) +
        (if i=a then isFour P a else 0) + (if i=b then isFour P b else 0) := by
    by_cases ix : i=x
    · simp [ix,h.distinct,hx.1.symm,hy.1.symm,add_comm]
    by_cases iy : i=y
    · have zero : jointFlag P y = 0 := by simp [P,jointFlag,isFour,sevenFlag,hood,merge]
      simp [iy,zero,h.distinct.symm,hx.2.1.symm,hy.2.1.symm]
    by_cases ia : i=a
    · subst i
      simpa only [if_neg ix,if_neg iy,ite_true,if_neg h.ab,add_zero] using mark a (.inl rfl)
    by_cases ib : i=b
    · subst i
      simpa only [if_neg ix,if_neg iy,if_neg ia,ite_true,add_zero] using mark b (.inr rfl)
    have row : (hood G i).card = (hood P i).card := by
      simpa only [P,if_neg (show ¬(i=a ∨ i=b) from fun t => t.elim ia ib),add_zero] using
        (h.row_size ix iy).symm
    simp [ix,iy,ia,ib,jointFlag,isFour,sevenFlag,row]
  have count := sum_le_sum (s:=univ) fun i _ => pt i
  simpa only [P,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,joint_sum] using count

theorem four_balance (four : (hood G x).card = 4 ∨ (hood G y).card = 4) :
    jointFlag (merge G x y) x + 1 = jointFlag G x + jointFlag G y := by
  have hsize := h.head_size
  unfold jointFlag isFour sevenFlag
  rcases four with e|e
  · rw [e,show (hood (merge G x y) x).card = (hood G y).card by omega]
    simp [add_comm]
  · rw [e,show (hood (merge G x y) x).card = (hood G x).card by omega]
    simp

theorem joint_markers (cap : ∀ i, (hood G i).card ≤ 7)
    (four : (hood G x).card = 4 ∨ (hood G y).card = 4) :
    joint (merge G x y) + 1 + sixFlag (merge G x y) a + sixFlag (merge G x y) b ≤
      joint G + isFour (merge G x y) a + isFour (merge G x y) b := by
  have := h.joint_change cap
  have := h.four_balance four
  omega

theorem potential_mono (cap : ∀ i, (hood G i).card ≤ 7)
    (active : 0 < fours G → (hood G x).card = 4 ∨ (hood G y).card = 4) :
    potential (merge G x y) ≤ potential G + 1 := by
  have ca := four_flag_le (merge G x y) a
  have cb := four_flag_le (merge G x y) b
  have ax := four_flag_total (merge G x y) a
  have bx := four_flag_total (merge G x y) b
  unfold potential
  by_cases hz : 0 < fours G
  · have := h.joint_markers cap (active hz)
    split_ifs <;> omega
  · have := h.joint_change cap
    have := joint_flag_le (merge G x y) x
    split_ifs <;> omega

end Contractible
end T22.Split.Layers
#print axioms T22.Split.Layers.Contractible.potential_mono
#print axioms T22.Split.Layers.Contractible.joint_markers
