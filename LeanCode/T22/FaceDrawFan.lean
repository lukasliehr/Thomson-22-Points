import T22.FaceDrawRay
import Mathlib.Tactic.Linarith

/-! The value in the sector immediately after a ray. A jump is the
contribution of exactly one oriented edge. -/
open T22.Drawing T22.DrawingCounts
open scoped Classical
noncomputable section
namespace T22.FaceDraw.Seed

variable {Y : Config} (s : Seed Y) {i j k l : L}

def left (i j k l : L) : ℤ :=
  if i=k then tick (s.side i l) - tick (s.prior i j l)
  else if i=l then -(tick (s.side i k) - tick (s.prior i j k))
  else cone (s.side k l) (s.side i l) (s.side k i) (s.orient i k l)

def moveSpoke (i j k : L) : ℤ :=
  spoke (s.side i j) (s.side i k) (s.side j k) (s.orient k i j)

def stepCost (i j : L) : ℤ :=
  if h : Adj Y i j then (if (s.index i ⟨j,h⟩).val = 0 then 1 else 0) else 0

def flow (i j k : L) : ℤ :=
  if k = i then 0 else if k = j then s.stepCost j i else -s.moveSpoke i j k

theorem left_reverse (hkl : k ≠ l) (i j : L) :
    s.left i j k l = -s.left i j l k := by
  by_cases hik : i = k
  · subst i
    simp [left,hkl]
  · by_cases hil : i = l
    · subst i
      simp [left,hkl.symm]
    · simp only [left,if_neg hik,if_neg hil,s.side_swap hkl,
        s.side_swap hil,s.side_swap hik,s.orient_swap hik hil hkl]
      simpa only [Bool.not_not,neg_neg] using
        (congrArg Neg.neg (cone_reverse (s.side k l) (s.side i l) (!(s.side i k))
          (s.orient i k l))).symm

theorem left_self (_hij : i ≠ j) : s.left i j i j = tick (s.side i j) := by
  simp [left,s.prior_self,tick]

theorem left_jump (hij : i ≠ j) :
    s.left i j i j - s.left j i i j = 1 := by
  rw [s.left_self hij,s.left_reverse hij,s.left_self hij.symm,s.side_swap hij]
  cases s.side i j <;> decide

theorem step_off (hij : Adj Y i j) (hjk : j ≠ k) (hjl : j ≠ l) :
    s.left j (s.follow j i (back hij)) k l = s.left j i k l := by
  simp [left,hjk,hjl]

theorem step_on (hij : Adj Y i j) (hjl : Adj Y j l) :
    s.left j (s.follow j i (back hij)) j l - s.left j i j l =
      s.stepCost j i - (if i=l then 1 else 0) := by
  simp only [left, if_true, stepCost,dif_pos (back hij)]
  linarith only [s.order_jump (back hij) hjl]

theorem edge_flow (hij : Adj Y i j) (hkl : Adj Y k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    s.left j i k l - s.left i j k l = s.flow i j k - s.flow i j l := by
  have h := guard_winding apex (s.Z i) (s.Z j) (s.Z k) (s.Z l)
    (s.pair _ _ (adj_ne hkl)) (s.pair _ _ (adj_ne hij)) (s.pair _ _ hil)
    (s.pair _ _ hik.symm) (s.pair _ _ hjl) (s.pair _ _ hjk.symm)
    (s.triple _ _ _ hik hil (adj_ne hkl)) (s.triple _ _ _ hjk hjl (adj_ne hkl))
    (s.triple _ _ _ hik.symm hjk.symm (adj_ne hij))
    (s.triple _ _ _ hil.symm hjl.symm (adj_ne hij))
    (s.no_four ⟨hij,hkl,hik,hil,hjk,hjl⟩)
  simp only [left,if_neg hjk,if_neg hjl,if_neg hik,if_neg hil,flow,if_neg hik.symm,
    if_neg hjk.symm,if_neg hil.symm,if_neg hjl.symm,moveSpoke]
  rw [s.side_swap hik.symm,s.side_swap hjk.symm]
  exact (show ∀ a b c d : ℤ, a-b=c-d → b-a = -c - -d from
    fun a b c d e => by linarith) _ _ _ _ h

theorem at_start (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    s.left j i i l - s.left i j i l = s.moveSpoke i j l := by
  have h := incident (s.side i j) (s.side i l) (s.side j l) (s.orient i j l)
  simp only [left,if_neg hij.symm,if_neg hjl,if_true,moveSpoke,
    s.rotate l i j, s.rotate j i l,s.orient_swap hij hil hjl]
  exact (show ∀ a b c : ℤ, a-b = 0-c → b-a = c from fun a b c e => by linarith) _ _ _ h

theorem spoke_swap (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    s.moveSpoke j i l = -s.moveSpoke i j l := by
  rw [moveSpoke,moveSpoke,s.side_swap hij,s.orient_swap hil.symm hjl.symm hij]
  exact spoke_reverse _ _ _ _

theorem starts (hij : Adj Y i j) (hil : Adj Y i l) :
    s.left j (s.follow j i (back hij)) i l - s.left i j i l = s.flow i j i - s.flow i j l := by
  by_cases h : j=l
  · subst l
    rw [s.left_reverse (adj_ne hij),s.left_reverse (adj_ne hij) i j]
    simp only [flow,if_true,if_neg (adj_ne hij).symm]
    exact
      have hco := s.step_on hij (back hij)
      have hj := s.left_jump (adj_ne hij).symm
      by rw [if_pos rfl] at hco; linarith only [hco,hj]
  · simp only [s.step_off hij (adj_ne hij).symm h,flow,if_true,if_neg (adj_ne hil).symm,if_neg (Ne.symm h)]
    simpa using s.at_start (adj_ne hij) (adj_ne hil) h

theorem ends (hij : Adj Y i j) (hjl : Adj Y j l) (hil : i ≠ l) :
    s.left j (s.follow j i (back hij)) j l - s.left i j j l = s.flow i j j - s.flow i j l := by
  have h := s.at_start (adj_ne hij).symm (adj_ne hjl) hil
  rw [s.spoke_swap (adj_ne hij) hil (adj_ne hjl)] at h
  have hj := s.step_on hij hjl
  simp only [flow,if_neg (adj_ne hij).symm,if_true,if_neg hil.symm,if_neg (adj_ne hjl).symm,
    if_neg hil] at hj ⊢
  linarith only [hj,h]

theorem flow_rule (hij : Adj Y i j) (hkl : Adj Y k l) :
    s.left j (s.follow j i (back hij)) k l - s.left i j k l =
      s.flow i j k - s.flow i j l := by
  by_cases h : i = k
  · subst k
    exact s.starts hij hkl
  · by_cases h' : i = l
    · subst l
      rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) i j]
      linarith only [s.starts hij (back hkl)]
    · by_cases h₁ : j=k
      · subst k
        exact s.ends hij hkl h'
      · by_cases h₂ : j=l
        · subst l
          rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) i j]
          linarith only [s.ends hij (back hkl) h]
        · rw [s.step_off hij h₁ h₂, s.edge_flow hij hkl h h' h₁ h₂]


def toll (i j k : L) : ℤ := if k=i ∨ k=j then 0 else s.moveSpoke i j k
def unitEdge (i j k l : L) : ℤ :=
  (if i=k ∧ j=l then 1 else 0) - (if i=l ∧ j=k then 1 else 0)

theorem jump_start (hij : Adj Y i j) (hil : Adj Y i l) :
    s.left i j i l - s.left j i i l =
    s.toll i j i - s.toll i j l + unitEdge i j i l := by
  by_cases hj : j=l
  · subst l
    simpa [toll,unitEdge,adj_ne hij] using s.left_jump (adj_ne hij)
  · simp [toll,unitEdge,adj_ne hil,(adj_ne hil).symm,hj,Ne.symm hj]
    linarith only [s.at_start (adj_ne hij) (adj_ne hil) hj]

theorem jump_end (hij : Adj Y i j) (hjl : Adj Y j l) (hil : i ≠ l) :
    s.left i j j l - s.left j i j l =
    s.toll i j j - s.toll i j l + unitEdge i j j l := by
  have h := s.at_start (adj_ne hij).symm (adj_ne hjl) hil
  simpa [s.spoke_swap (adj_ne hij) hil (adj_ne hjl),toll,unitEdge,adj_ne hij,
    (adj_ne hjl).symm,hil,hil.symm] using h

theorem unit_swap (i j k l : L) : unitEdge i j k l = -unitEdge i j l k := by
  unfold unitEdge
  rw [neg_sub]

theorem jump_edge (hij : Adj Y i j) (hkl : Adj Y k l) :
    s.left i j k l - s.left j i k l =
    s.toll i j k - s.toll i j l + unitEdge i j k l := by
  by_cases h : i=k
  · subst k
    exact s.jump_start hij hkl
  · by_cases h' : i=l
    · subst l
      rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) j i,unit_swap i j k i]
      linarith only [s.jump_start hij (back hkl)]
    · by_cases h₁ : j=k
      · subst k
        exact s.jump_end hij hkl h'
      · by_cases h₂ : j=l
        · subst l
          rw [s.left_reverse (adj_ne hkl),s.left_reverse (adj_ne hkl) j i,unit_swap i j k j]
          linarith only [s.jump_end hij (back hkl) h]
        · have he := s.edge_flow hij hkl h h' h₁ h₂
          simp [unitEdge,flow,toll,h,h',h₁,h₂,Ne.symm h,Ne.symm h',Ne.symm h₁,Ne.symm h₂] at he ⊢
          linarith only [he]

end T22.FaceDraw.Seed
