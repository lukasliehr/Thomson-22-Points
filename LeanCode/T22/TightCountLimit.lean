import T22.TightCntResum
import T22.TightCntReady
import T22.FaceLimit

/-! A degree-16 comparison. The univariate and signed budget checks are
independent of the degree distribution and require only the four
remaining polynomial inequalities in `rowTight.Checked`. -/
noncomputable section
namespace T22.Drawing.Three
open DrawingCounts TightCnt

def limit (r : Row) (m : ℤ) := ((r.A + 2*r.B + 10*r.C)*m + r.C*4)*2^49

theorem margin : tight16.C ≤ 0 ∧ limit tight16 54 < tight16.L ∧ limit tight16 60 < tight16.L :=
  by decide +kernel

variable {Y : Config} {T : Atlas} {q : ℕ}

theorem apply_row {s : DrawingStats Y} {r : Row} (hd : Degrees Y)
    (hr : Reduced s) (hu : energy Y ≤ 185.28753615) (h : r.summed s)
    (good : r.C ≤ 0 ∧ limit r 54 < r.L ∧ limit r 60 < r.L) :
    nDeg Y 4 + nDeg Y 7 ≤ 3 := by
  obtain ⟨hc,a,b⟩ := good
  by_contra bad
  have e₁ := s.euler
  have e₂ := s.twice
  have e₃ := hr.connected
  have e₄ := hr.triQuad
  have e₅ := degree_counts hd
  have hz : H s = 0 := by unfold H;omega
  have he : 4 ≤ defect s := by unfold defect;omega
  have he' := mul_le_mul_of_nonpos_left he hc
  have hs := Row.expanded hu h
  rw [hz,mul_zero,add_zero] at hs
  have hl : 54 ≤ (s.edges : ℤ) := by exact_mod_cast hr.minEdges
  have hh : (s.edges : ℤ) ≤ 60 := by exact_mod_cast hr.maxEdges
  unfold limit at a b
  rcases le_total 0 (r.A+2*r.B+10*r.C) with c|c
  · linarith only [b,hs,he',mul_le_mul_of_nonneg_left hh c]
  · linarith only [a,hs,he',mul_le_mul_of_nonpos_left hl c]

theorem contact (valid : rowTight.Checked) (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (num : Numerical Y) :
    nDeg Y 4 + nDeg Y 7 ≤ 3 :=
  have hd := valid_degrees num.poles hu
  have ⟨a⟩ := geometry Y ha num.gaps hd num.noncrossing (num.cover hu) (clear ha num.gaps) (thin ha num.gaps)
  have hr := DrawingCounts.reduce hd _ hu (num.counts a.h hd a.K a.fac) (a.h.edge_common a.fac)
  have h := Data.sum_on_map preparedTight valid ha hs (fun i j e => (num.gaps.cap i j e).le)
    a.h hd a.K a.fac hd.upper
  apply_row hd hr hu h margin

theorem mesh (valid : rowTight.Checked) (ha : admissible Y) (hs : Stationary Y)
    (hu : energy Y ≤ 185.28753615) (num : Numerical Y) (hc : Certified Y T q) :
    T.fours ≤ 3 :=
  (Tight.mesh_le hc).trans ((Nat.le_add_right _ _).trans (contact valid ha hs hu num))

#print axioms margin
#print axioms mesh
end T22.Drawing.Three
