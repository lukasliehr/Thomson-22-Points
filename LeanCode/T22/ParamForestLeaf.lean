import T22.ParamForestOuter
import T22.ParamForestStar
import T22.PriceChartForest

/-! An angular chart split is accepted only if all the local checks
for the same label order and the same cell bound its energy strictly. -/
noncomputable section
namespace T22.Price.Chart.Forest
open CAP Rank Rank.Labels
set_option maxHeartbeats 1100000

def symmetricTest (L : Limits) :=
  allPairs fun i j =>
    (L.required i j == L.required j i) && (L.allowed i j == L.allowed j i) &&
      Nat.beq (L.begin i j) (L.begin j i) && Nat.beq (L.stop i j) (L.stop j i)

theorem symmetric_ok {L : Limits} (h : symmetricTest L = true) : L.symmetric :=
  have r (i j : Label) := allPairs_sound h i j
  by
    simp only [Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at r
    exact ⟨fun i j => (r i j).1.1.1,fun i j => (r i j).1.1.2,
      fun i j => (r i j).1.2,fun i j => (r i j).2⟩

def paid (q : ℕ) (L : Limits) (d : Detail) (address : ℕ) :=
  symmetricTest L && Outer.valid q L d.input &&
    Stars.validate q L d.input.base address &&
    decide (18528753615*2^56 < 100000000*d.amount)

theorem accept {q : ℕ} {L : Limits} {D : Cell} {d : Detail} {address : ℕ}
    (hc : L.covers q D) (h : paid q L d address = true) (e : accepts q L d = true) :
    Cell.Closed q D := by
  obtain ⟨a,f⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨b,hv⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨hs,ho⟩ := Bool.and_eq_true_iff.mp b
  have hp : Positive d.plan.sheet.prices := by
    change Positive (Replay.record d.input.base).sheet.prices
    simp only [Record.sheet,Replay.record]
    constructor <;> positivity
  have ht : 18528753615*(2:ℝ)^56 < 100000000*d.amount := by
    exact_mod_cast (show 18528753615*2^56 < 100000000*d.amount from of_decide_eq_true f)
  exact Cell.Closed.accept (p := d.plan)
    ⟨⟨Outer.corners ho,d.beta_pos⟩,hp,Stars.star_check (Outer.graph ho) hc hv,
      triangle hc (symmetric_ok hs) e,Outer.single hc ho (fun i => d.α i / 2^30) (fun i j => d.β i j / 2^30) d.transfer,
      by rw [ceiling]; linarith only [ht,Detail.amount_le d]⟩

end T22.Price.Chart.Forest
#print axioms T22.Price.Chart.Forest.accept
