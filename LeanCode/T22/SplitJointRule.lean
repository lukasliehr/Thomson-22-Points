import T22.SplitJoint

/-! For parents with f+n ≥ 24 the joint bound is inherited with
no slack. A four participates in the preferred contraction, and
the next state is again in this range. -/
noncomputable section
namespace T22.Split.Layers
open Finset Rank.Labels

def JointLimit (B n : ℕ) (G : AdjTable) : Prop :=
  24 ≤ fours G+n → joint G+n ≤ 22+B

def MarkerLimit (B n : ℕ) (G : AdjTable) (a b : Vertex) : Prop :=
  24 ≤ fours G+n →
  joint G+n + sixFlag G a + sixFlag G b ≤ 20+B + isFour G a + isFour G b

variable {G H : AdjTable} {B n : ℕ} {x y a b : Vertex}

theorem same_joint {p : Equiv.Perm Vertex} (h : ∀ i j, G i j = H (p i) (p j)) :
    joint G = joint H := by
  rw [←joint_sum,←joint_sum]
  simp only [jointFlag,isFour,sevenFlag,degree_rename h]
  exact Equiv.sum_comp p (fun i =>
    (if (hood H i).card=4 then (1:ℕ) else 0)+(if (hood H i).card=7 then (1:ℕ) else 0))

theorem same_four {p : Equiv.Perm Vertex} (h : ∀ i j, G i j = H (p i) (p j)) :
    fours G = fours H := (T22.Split.counts (σ:=p)
      (f:=fun i => (hood G i).card) (t:=fun i => (hood H i).card) (degree_rename h)).1

theorem JointLimit.pull (h : JointLimit B n H) (s : Same G H) : JointLimit B n G :=
  let ⟨_,ep⟩ := s
  by simpa only [JointLimit,same_joint ep,same_four ep] using h

theorem MarkerLimit.pull {p : Equiv.Perm Vertex} (s : ∀ i j, G i j = H (p i) (p j))
    (h : MarkerLimit B n H a b) : MarkerLimit B n G (p.symm a) (p.symm b) :=
  by simpa only [MarkerLimit,same_joint s,same_four s,isFour,sixFlag,degree_rename s,p.apply_symm_apply] using h

theorem MarkerLimit.bound (h : MarkerLimit B n G a b) : JointLimit B n G :=
  fun active => by
    have := h active
    have := four_flag_le G a
    have := four_flag_le G b
    omega

theorem MarkerLimit.both (h : MarkerLimit B n G a b)
    (active : 24 ≤ fours G+n) (top : 22+B ≤ joint G+n) :
    (hood G a).card=4 ∧ (hood G b).card=4 := by
  have t := h active
  unfold isFour at t
  split_ifs at t <;> omega

theorem MarkerLimit.near (h : MarkerLimit B n G a b)
    (active : 24 ≤ fours G+n) (top : 21+B ≤ joint G+n) :
    ((hood G a).card=4 ∨ (hood G b).card=4) ∧
    (hood G a).card≠6 ∧ (hood G b).card≠6 := by
  have t := h active
  unfold isFour sixFlag at t
  split_ifs at t <;> omega

theorem Contractible.joint_rule (h : Contractible G x y a b)
    (hn : n < 22) (cap : ∀ i, (hood G i).card ≤ 7)
    (rule : Pivot (fours (merge G x y)) (n+1) G x y)
    (next : JointLimit B (n+1) G) :
    MarkerLimit B n (merge G x y) a b := by
  intro active
  have hit := rule.endpoint (by omega)
  have step : fours (merge G x y) + n ≤ fours G + (n+1) := by
    have cnt := h.change_fours
    have e := h.pivots
    rcases e with z|z
    · omega
    · rcases hit with hx|hy
      · have e := z.2.1
        simp [isFour,hx] at e
      · have e := z.2.2
        simp [isFour,hy] at e
  have later := next (active.trans step)
  have exact_hit := h.joint_markers cap hit
  omega

theorem on_atlas {T : Drawing.Atlas} (h : T.fours +
    (univ.filter fun i => T.degree i=7).card ≤ B) : JointLimit B 22 (relation T) := by
  have d (i) : (hood (relation T) i).card = T.degree i :=
    congrArg Finset.card (relation_hood T i)
  have f : joint (relation T) ≤ B := by
    simpa only [joint,fours,sevens,d,Drawing.Atlas.fours] using h
  intro _
  omega

end T22.Split.Layers
#print axioms T22.Split.Layers.Contractible.joint_rule
#print axioms T22.Split.Layers.MarkerLimit.both
#print axioms T22.Split.Layers.MarkerLimit.near
