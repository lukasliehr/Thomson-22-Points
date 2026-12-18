import T22.ParamPoleProofOutside
import T22.ParamPoleProofStrong
import T22.ParamPoleProofWeak
import T22.ParamPoleProofRim
import T22.LocalSeven

/-! Transfer each polynomial comparison to the corresponding triangle
of the completed fan, or to a pair outside the link. -/
noncomputable section
namespace T22.Seven.Pole
open ForceVal
open ForceBern (Span det)
open Price.Chart (box turn)
set_option maxHeartbeats 1600000

theorem weak {x : ℝ} (h : x ∈ box true false) : (Span.mk 334 475).contains x := by
  norm_num [Price.Chart.box,Span.contains] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem strong {x : ℝ} (h : x ∈ box false false) : (Span.mk 475 795).contains x := by
  norm_num [Price.Chart.box,Span.contains] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem rim {x : ℝ} (h : x ∈ box false true) : (Span.mk 515 795).contains x := by
  norm_num [Price.Chart.box,Span.contains] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem promote {x y z h H : ℝ} (he : h ≤ H)
    (hp : 0 ≤ eight.slack 2 0 0 x y z + bonus true x y h) :
    0 ≤ eight.slack 2 0 0 x y z + bonus true x y H := by
  have hv : 0 ≤ rate := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  simp only [bonus,if_true] at hp ⊢
  linarith only [hp,mul_le_mul_of_nonneg_left he hv]

theorem contact {x y z : ℝ} (hx : x ∈ box true false)
    (hy : y ∈ box false true) (hz : z ∈ box false true) (hd : 0 ≤ det x y z) :
    0 ≤ eight.slack 2 0 0 x y z + bonus true x y (Strong.angle z x y - turn x y z / 4) :=
  promote ((Hw_le hx hy hz).trans_eq (by ring))
    (BankWeak.done x y z (weak hx) (rim hy) (rim hz) hd)

theorem on_sector {x y z : ℝ} (hr : Region x y z) (hd : 0 ≤ det x y z) :
    0 ≤ eight.slack 2 0 0 x y z + bonus true x y (sector x y z) := by
  unfold Region at hr
  rw [sector]
  by_cases a : x < 0.475
  · rw [if_pos a] at hr ⊢
    exact contact hr.1 hr.2.1 hr.2.2 hd
  rw [if_neg a] at hr ⊢
  by_cases b : y < 0.475
  · rw [if_pos b] at hr ⊢
    have h := contact hr.1 hr.2.1 hr.2.2 (hd.trans_eq (ForceCross.det_swap _ _ _))
    have e : eight.slack 2 0 0 x y z = eight.slack 2 0 0 y x z := by
      unfold ForceVal.Data.slack ForceVal.Data.mixed
      ring
    have es : Strong.angle z x y = Strong.angle z y x := by simp only [Strong.angle,mul_comm]
    have g (v : ℝ) : bonus true x y v = bonus true y x v := by simp [bonus,add_comm]
    rw [e,es,g]
    exact h
  rw [if_neg b] at hr ⊢
  rw [sub_zero]
  split at hr
  · exact promote (Hr_le hr.1 hr.2.1 hr.2.2)
      (BankRim.done x y z (rim hr.2.1) (rim hr.2.2) (weak hr.1) hd)
  · exact promote (Hn_le hr.1 hr.2.1 hr.2.2)
      (BankStrong.done x y z (strong hr.2.1) (strong hr.2.2) (strong hr.1) hd)

theorem both {Y : Config} (m : Mesh Y) (ha : admissible Y) (hc : ForceVal.cap Y)
    {i j : Rank.Label} (h : (i,j) ∈ links) :
    0 ≤ eight.slack 2 0 0 (u Y i) (u Y j) (Rank.TripleSum.gram Y i j) +
      bonus (m.e i j) (u Y i) (u Y j) (sector (u Y i) (u Y j) (Rank.TripleSum.gram Y i j)) := by
  have hd : 0 ≤ det (u Y i) (u Y j) (Rank.TripleSum.gram Y i j) := ForceBern.gram_det ha 0 i j
  cases he : m.e i j
  · have a : i < j ∧ i ≠ 0 ∧ j.val ≤ 8 := (Finset.mem_filter.mp h).2
    have ne : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt a.1)
    have h₀ (k : Rank.Label) (hk : k ≠ 0) (hu : k.val ≤ 8) :
        (Span.mk 334 795).contains (u Y k) := by
      have lb := m.inside k hk hu
      have ub : u Y k ≤ 0.795 := hc 0 k hk.symm
      norm_num [Span.contains]
      constructor <;> linarith only [lb,ub]
    have h₁ : (Span.mk (-1000) 475).contains (Rank.TripleSum.gram Y i j) := by
      have ht := m.other i j h he
      norm_num [Span.contains]
      constructor <;> linarith only [ht,ForceVal.gram_lower ha i j]
    exact BankOutside.done _ _ _ (h₀ i a.2.1 (le_trans (show i.val ≤ j.val from a.1.le) a.2.2))
      (h₀ j ne a.2.2) h₁ hd
  · exact on_sector (m.strong i j h he) hd

end T22.Seven.Pole
#print axioms T22.Seven.Pole.both
