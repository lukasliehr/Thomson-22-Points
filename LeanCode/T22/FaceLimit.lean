import T22.FaceComplete
import T22.ForceCntResum

/-!
# Eliminating the last possible fifth degree-four vertex

Five degree-four vertices use the entire defect allowance. It follows
that the contact graph has maximum degree six. A C07 multiplier specialized
to this upper degree can then be used on the same contact map.
-/
noncomputable section
open Finset T22.Drawing T22.DrawingCounts T22.ForceCnt
namespace T22.Drawing.Tight

variable {Y : Config} {T : Atlas} {q : ℕ}

def limit (r : Row) (m : ℤ) :=
  ((r.A+2*r.B+10*r.C)*m + r.C * 5) * 2^49

def Accept (D : ForceCnt.Data) : Prop := D.maxval = 6 ∧
  limit D.row 54 < D.row.L ∧ limit D.row 60 < D.row.L

theorem contradiction {s : DrawingStats Y} {r : Row} (hd : Degrees Y)
    (hr : Reduced s) (hu : energy Y ≤ 185.28753615) (h : r.summed s)
    (a : limit r 54 < r.L) (b : limit r 60 < r.L)
    (eq : nDeg Y 4 + nDeg Y 7 = 5) : False :=
  have e₁ := s.euler
  have e₂ := s.twice
  have e₃ := hr.connected
  have e₄ := hr.triQuad
  have e₅ := degree_counts hd
  have hz : H s = 0 := by unfold H; omega
  have he : defect s = 5 := by unfold defect;omega
  have hs : r.L ≤ limit r s.edges :=
    by
      have h' := Row.expanded hu h
      rw [hz,he,mul_zero,add_zero] at h'
      exact h'
  have hl : 54 ≤ (s.edges : ℤ) := by exact_mod_cast hr.minEdges
  have hh : (s.edges : ℤ) ≤ 60 := by exact_mod_cast hr.maxEdges
  by
    unfold limit at a b hs
    rcases le_total 0 (r.A+2*r.B+10*r.C) with c|c
    · linarith only [b,hs,mul_le_mul_of_nonneg_left hh c]
    · linarith only [a,hs,mul_le_mul_of_nonpos_left hl c]

theorem six {s : DrawingStats Y} (hd : Degrees Y) (hr : Reduced s)
    (five : 5 ≤ nDeg Y 4) : ∀ i, degree Y i ≤ 6 :=
  fun i => le_of_not_gt fun h =>
    have hx : degree Y i = 7 := le_antisymm (hd.upper i) h
    have hi : 0 < nDeg Y 7 := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,hx⟩⟩
    by have := hr.maxDefect;omega

theorem eliminate {D : ForceCnt.Data} (ok : Accept D) (prep : D.Prepared) (valid : D.Checked)
    (ha : admissible Y) (hs : Stationary Y) (hu : energy Y ≤ 185.28753615) (num : Numerical Y) :
    nDeg Y 4 ≤ 4 :=
  have hd := valid_degrees num.poles hu
  have ⟨a⟩ := geometry Y ha num.gaps hd num.noncrossing (num.cover hu) (clear ha num.gaps) (thin ha num.gaps)
  have hr := DrawingCounts.reduce hd _ hu (num.counts a.h hd a.K a.fac) (a.h.edge_common a.fac)
  le_of_not_gt fun five =>
    have hm : ∀ i, degree Y i ≤ D.maxval := fun i => (six hd hr five i).trans_eq ok.1.symm
    have h := Data.sum_on_map prep valid ha hs (fun i j h => (num.gaps.cap i j h).le)
      a.h hd a.K a.fac hm
    contradiction hd hr hu h ok.2.1 ok.2.2 (by have := hr.maxDefect;omega)

theorem mesh_le (hc : Certified Y T q) : T.fours ≤ nDeg Y 4 :=
  card_le_card fun i hi =>
    have he : T.degree i = 4 := (mem_filter.mp hi).2
    have h : degree Y i ≤ T.degree i := card_le_card (hc.subset i)
    mem_filter.mpr ⟨mem_univ i,le_antisymm (h.trans_eq he) (hc.lower i)⟩

end T22.Drawing.Tight
