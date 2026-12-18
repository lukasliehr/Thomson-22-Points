import T22.JetPay
import T22.LocalThree
import T22.MomentContext

/-! A cut tree may reuse a witness higher up in the tree if two sharper
global budgets are available. The tests within each cell are unchanged.
Every terminal depends on the same actual marking. -/
noncomputable section
namespace T22.Price.Chart.Cap
open Real Finset Forest Strong Rank.Labels
open Rank (Label pairs)
open Rank.Star (extreme)
open scoped Classical RealInnerProductSpace
set_option maxHeartbeats 1600000

structure Witness (Y : Config) (q : ℕ) : Prop extends Moment.Marked.Context Y q where
  three : Census.Three.ThreeBound Y
  ten : (∑ i, (actual Y q i).card) ≤ 10

def Defeat (q : ℕ) (P : History) :=
  ∀ D, P.Encloses q D → ∀ Y, Witness Y q → D.Holds Y q → ceiling < energy Y

def Closed (q : ℕ) := ∀ Y, Witness Y q → ceiling < energy Y

variable {q : ℕ} {Y : Config} {P : History} {D : Cell}

theorem prior (h : Forest.Good q P) : Defeat q P :=
  fun d hd _ a hc => Cell.sound a.s a.c a.f a.weak (h d hd) hc

theorem flag (i j : Label) (l : Defeat q (P.pin i j true)) (r : Defeat q (P.pin i j false)) :
    Defeat q P :=
  fun _ hd y a hc =>
    (Bool.eq_false_or_eq_true (decide (j ∈ actual y q i))).elim
      (fun e => l _ (History.flagged hd i j true) y a ⟨⟨hc.1,e⟩,hc.2⟩)
      (fun e => r _ (History.flagged hd i j false) y a ⟨⟨hc.1,e⟩,hc.2⟩)

theorem cut (i j : Label) (k : ℕ) (l : Defeat q (P.bound i j k false))
    (r : Defeat q (P.bound i j k true)) : Defeat q P :=
  fun _ hd y a hc =>
    (le_total ⟪y i,y j⟫ (limit q i j k)).elim
      (fun e => l _ (History.clipped hd i j k false) y a (Cell.below hc i j _ e))
      (fun e => r _ (History.clipped hd i j k true) y a (Cell.below hc i j _ e))

theorem done (h : Defeat q History.start) : Closed q :=
  fun Y s => h _ (History.initial q) Y s ⟨trivial,fun _ _ => Set.mem_univ _⟩

def bonus2 (p : Prices) := bonus p + 2*(p.A+p.C)

theorem tighter (w : Witness Y q) {p : Prices} (hp : Positive p) :
    (∑ i, star q p i (actual Y q i)) + bonus2 p ≤
      pairs (rebate q (actual Y q) p) :=
  have hw := admissible_stars w.s w.c w.weak
  have hv : ∑ i, (extreme q i (actual Y q i):ℝ) ≤ 3 :=
    by exact_mod_cast (show (∑ i, extreme q i (actual Y q i)) ≤ 3 from (extreme_actual w.s).trans_le w.three)
  have h₁ : 2 ≤ ∑ i, ((actual Y q i).card:ℝ) := by exact_mod_cast hw.least
  have h₂ : (∑ i, ((actual Y q i).card:ℝ)) ≤ 10 := by exact_mod_cast w.ten
  by
    unfold bonus2 bonus
    linarith only [cancellation p hw, mul_le_mul_of_nonneg_left hv hp.a,
      mul_le_mul_of_nonneg_left h₁ hp.b, mul_le_mul_of_nonneg_left h₂ hp.c]

theorem floor (w : Witness Y q) {p : Plan} (hp : Positive p.sheet.prices)
    (hs : ∀ i, p.sheet.starLo i ≤ star q p.sheet.prices i (actual Y q i))
    (ok : Correct q p) (ht : TriangleLower p q Y) (he : SingleLower p q Y) :
    p.budget + 2*(p.sheet.prices.A+p.sheet.prices.C) ≤ energy Y :=
  have stars : (∑ i, p.sheet.starLo i) + bonus2 p.sheet.prices ≤
      pairs (rebate q (actual Y q) p.sheet.prices) :=
    (add_le_add_left (sum_le_sum (s := univ) fun i _ => hs i) _).trans (tighter w hp)
  have hu := summed w.s w.f ok ht he
  have hz := Rank.zonal_trace p.sheet.F w.s.minimal.1 (by decide)
  by
    unfold residual at hu
    rw [Rank.pairs_sub, Rank.pairs_sub, charge_sum w.s p] at hu
    unfold Plan.budget Sheet.total
    unfold bonus2 at stars
    linarith only [stars,hu,hz]

theorem triangles (w : Witness Y q) (h : D.Holds Y q) {p : Plan}
    (l : Triangles D q p) : TriangleLower p q Y :=
  have e := Cell.within w.s w.c w.weak h
  fun i j k t =>
    let ⟨⟨a,b⟩,c⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
      from by simpa only [face,Bool.and_eq_true] using t
    have r := l _ e _ _ _ t _ (h.2 i j) _ (h.2 i k) _ (h.2 j k)
      (fit_actual w.s w.c _ _ (different a)) (fit_actual w.s w.c _ _ (different b))
      (fit_actual w.s w.c _ _ (different c))
    have u := (cyclic_face q i j k).symm.trans t
    have v := (cyclic_face q j k i).symm.trans u
    by simpa only [fee_eq t,fee_eq u,fee_eq v,real_inner_comm (Y i) (Y j),
      real_inner_comm (Y i) (Y k),real_inner_comm (Y j) (Y k)] using r

end T22.Price.Chart.Cap
