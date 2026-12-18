import T22.PregraphWeakLift

/-! Inserted-face recovery in the common three-point comparison. -/
noncomputable section
namespace T22.Pregraph.Data
open Rank
open Rank.TripleSum ForceLocal

variable {D : Data} {Y : Frame} {r : ℕ}

def balance (D : Data) (r : ℕ) (Y : Frame) (i j k : I) :=
  D.bonus Y i j k - shares (cornerFee r Y) i j k

theorem Inputs.improved (h : D.Inputs Y) (hc : D.Checked) (hr : D.Levy r)
    (i j k : I) (a : i < j) (b : j < k) :
    D.c/2^49 + rootMixed (D.corr Y) i j k ≤
      shares (fun u v _ => D.price Y u v / 20) i j k + D.balance r Y i j k :=
  have c := (a.trans b).ne
  have ht := hr.on_mesh hc Y a.ne c b.ne
  have hm := h.mixed_bound a.ne c b.ne
  by
    simp only [balance,shares,cornerFee,Pregraph.total,price,bonus,comp,slack,
      tag_swap Y k j,tag_swap Y j i,tag_swap Y k i] at ht ⊢
    linarith only [ht,hm]

theorem Inputs.stronger (h : D.Inputs Y) (hs : Stationary Y) (hc : D.Checked)
    (hr : D.Levy r) :
    1540 * (D.c / 2^49) - 22 * ((D.row.squareSum:ℝ) / 2^98) ≤
      energy Y + (triples (D.bonus Y) - (losses Y:ℝ) * scale r) :=
  have ht := account (Y := Y) (fun u v _ => D.price Y u v / 20)
    (rootMixed (D.corr Y)) (fun _ _ _ => D.c / 2^49) (D.balance r Y)
    (rootPair (D.corr Y)) (D.zone Y)
    (fun _ _ => 0) (fun _ _ => 0) (rootConst (D.corr Y)) (22 * D.mass)
    (ForceVal.corrected_pos h.adm hs (D.columns Y) (D.weights Y)) (D.zone_positive h.adm)
    h.on_pair (h.improved hc hr)
  have be : triples (D.balance r Y) = triples (D.bonus Y) - (losses Y:ℝ) * scale r :=
    (triple_sub _ _).trans (congrArg (triples (D.bonus Y) - ·) (fee_sum Y r))
  by simpa only [be,triples_constant,D.zero,
       show pairs (fun _ _ => (0:ℝ)) = 0 by simp [pairs],
       sub_zero, add_zero, h.prep.mass] using! ht

end T22.Pregraph.Data
