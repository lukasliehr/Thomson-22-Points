import T22.TwoData
import T22.Candidate
import CAP.PSD.Sound
import CAP.Enum.ListSound

/-! Check the three fixed endpoint budgets and all leading and
bordering rows of the full Gram matrices, using integer arithmetic. -/
namespace T22.Two
open CAP.Enum
noncomputable section

def dimensions : List Nat := [17,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3]

def accepted (w : Witness) : Bool :=
  (w.force.length == 15) && ((w.leg.length == 16) &&
  ((w.blocks.map (fun b => b.par.n) == dimensions) &&
  (decide (18528753615 * 2^52 < 1540 * w.bound * 10^8) &&
    allList (fun b => CAP.PSD.check b.par b.rows b.cols) w.blocks)))

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

theorem checked : allList accepted witnesses = true := by decide +kernel

theorem inventory :
    witnesses.map Witness.endpoint = [435,475,515] ∧
    (witnesses.flatMap Witness.blocks).length = 48 := by decide +kernel

def bound (w : Witness) : ℝ := (w.bound : ℝ) / 2^52
def weight (w : Witness) (k : Nat) : ℝ := ((w.leg.getD k 0 : Nat) : ℝ) / 2^52
def τ (w : Witness) : ℝ := (w.tau : ℝ) / 2^52

def Block.matrix (b : Block) : Matrix (Fin b.par.n) (Fin b.par.n) ℝ :=
  ((1:ℝ)/2^53) • ((CAP.PSD.gram b.par b.rows).map (Int.cast : ℤ → ℝ))

theorem specification {w : Witness} (hw : w ∈ witnesses) :
    w.force.length = 15 ∧ w.leg.length = 16 ∧
    (w.blocks.map fun b => b.par.n) = dimensions ∧
    18528753615 * 2^52 < 1540 * w.bound * 10^8 ∧
    (∀ b ∈ w.blocks, CAP.PSD.check b.par b.rows b.cols = true) := by
  simpa only [accepted,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,
    allList_iff] using (allList_iff _ _).mp checked w hw

theorem positive {w : Witness} (hw : w ∈ witnesses) {b : Block}
    (hb : b ∈ w.blocks) : b.matrix.PosDef :=
  (CAP.PSD.check_sound b.par b.rows b.cols ((specification hw).2.2.2.2 b hb)).smul
    (by norm_num : (0:ℝ) < 1/2^53)

theorem positive_budget {w : Witness} (hw : w ∈ witnesses) :
    ceiling < 1540 * bound w :=
  have h1 : (18528753615:ℝ) * 2^52 < 1540 * (w.bound:ℝ) * 10^8 := by
    exact_mod_cast (specification hw).2.2.2.1
  have h2 := (div_lt_div_iff₀ (by norm_num : (0:ℝ)<10^8) (by norm_num : (0:ℝ)<2^52)).mpr h1
  by simpa only [ceiling,bound,mul_div_assoc,show (185.28753615:ℝ)=18528753615/10^8 by norm_num] using h2

theorem weight_nonneg (w : Witness) (k : Nat) : 0 ≤ weight w k :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

end
end T22.Two
