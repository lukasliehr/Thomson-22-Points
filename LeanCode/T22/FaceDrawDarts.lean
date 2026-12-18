import T22.FaceDrawFan
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Number the edges and the face orbits, and transport the vertex cycles to darts. -/
noncomputable section
open T22.Drawing T22.DrawingCounts
open scoped Classical
namespace T22.FaceDraw

abbrev Link (Y : Config) := {p : L × L // p.1 < p.2 ∧ Adj Y p.1 p.2}
def nLinks (Y : Config) := Fintype.card (Link Y)
abbrev D (Y : Config) := Dart (Fin (nLinks Y))
abbrev RayPair (Y : Config) := Σ i, Ray Y i

variable {Y : Config}
def ends (e : Fin (nLinks Y)) := (Fintype.equivFin (Link Y)).symm e

def head (d : D Y) : L := if d.1 then (ends d.2).val.2 else (ends d.2).val.1

theorem endpoints_adj (d : D Y) : Adj Y (head d) (head (rev d)) := by
  rcases d with ⟨b,e⟩
  cases b <;> first | exact (ends e).property.2 | exact back (ends e).property.2

theorem head_simple (d e : D Y) (h₁ : head d = head e) (h₂ : head (rev d) = head (rev e)) :
    d = e := by
  rcases d with ⟨a,i⟩
  rcases e with ⟨b,j⟩
  have left := (ends i).property.1
  exact
    have right := (ends j).property.1
    have same (h : (ends i).val.1 = (ends j).val.1) (g : (ends i).val.2 = (ends j).val.2) :
        i = j := (Fintype.equivFin _).symm.injective (Subtype.ext (Prod.ext h g))
    have opp (h : (ends i).val.1 = (ends j).val.2) (g : (ends i).val.2 = (ends j).val.1) :
        False := right.not_ge (by rw [← h,← g]; exact left.le)
    by
      cases a <;> cases b <;> simp only [head,rev,Bool.not_true,Bool.not_false,
        Bool.false_eq_true, if_pos, if_neg,not_false_eq_true] at h₁ h₂ ⊢
      · exact congrArg (Prod.mk false) (same h₁ h₂)
      · exact (opp h₁ h₂).elim
      · exact (opp h₂ h₁).elim
      · exact congrArg (Prod.mk true) (same h₂ h₁)

theorem head_surj {i j : L} (h : Adj Y i j) :
    ∃ d : D Y, head d = i ∧ head (rev d) = j := by
  rcases lt_or_gt_of_ne (adj_ne h) with hij|hji
  · refine ⟨(false, Fintype.equivFin _ (⟨(i,j),hij,h⟩ : Link Y)),?_⟩
    simp [head,rev,ends]
  · refine ⟨(true, Fintype.equivFin _ (⟨(j,i),hji,back h⟩ : Link Y)),?_⟩
    simp [head,rev,ends]

def toRay (d : D Y) : RayPair Y :=
  ⟨head d, ⟨head (rev d), endpoints_adj d⟩⟩

def dst (p : RayPair Y) : L := p.2.val

theorem toRay_inj : Function.Injective (toRay : D Y → RayPair Y) :=
  fun d e h => head_simple d e (congrArg Sigma.fst h) (congrArg dst h)

theorem ext_ray {d : D Y} {i j : L} (h : Adj Y i j)
    (hi : head d = i) (hj : head (rev d) = j) : toRay d = ⟨i,⟨j,h⟩⟩ := by
  subst i
  subst j
  rfl

theorem toRay_onto : Function.Surjective (toRay : D Y → RayPair Y) := by
  rintro ⟨i,j,h⟩
  exact let ⟨d,a,b⟩ := head_surj (show Adj Y i j from h); ⟨d,ext_ray h a b⟩

def equivRay (Y : Config) : D Y ≃ RayPair Y :=
  Equiv.ofBijective toRay ⟨toRay_inj,toRay_onto⟩

def reverse (Y : Config) : Equiv.Perm (D Y) where
  toFun := rev
  invFun := rev
  left_inv := rev_rev
  right_inv := rev_rev

namespace Seed
variable (s : Seed Y)

def turnPerm : Equiv.Perm (D Y) :=
  (equivRay Y).trans ((Equiv.sigmaCongrRight s.predecessor).trans (equivRay Y).symm)

def step : Equiv.Perm (D Y) := (reverse Y).trans s.turnPerm

theorem turn_toRay (d : D Y) :
    toRay (s.turnPerm d) = ⟨head d,s.predecessor (head d) ⟨head (rev d),endpoints_adj d⟩⟩ := by
  change equivRay Y _ = _
  exact (equivRay Y).apply_symm_apply _

theorem step_head (d : D Y) : head (s.step d) = head (rev d) :=
  congrArg Sigma.fst (s.turn_toRay (rev d))

theorem step_target (d : D Y) :
    head (rev (s.step d)) = s.follow (head (rev d)) (head d) (back (endpoints_adj d)) := by
  have he := congrArg dst (s.turn_toRay (rev d))
  simpa only [dst,toRay, rev_rev, follow] using! he

theorem cycle_heads (d e : D Y) (he : head d = head e) :
    ∃ n : ℕ, (s.step ∘ rev)^[n] d = e := by
  have h : Function.Semiconj toRay (s.step ∘ rev) (Equiv.sigmaCongrRight s.predecessor) := by
    intro d
    simpa only [Function.comp_apply,step,Equiv.trans_apply,reverse,Equiv.coe_fn_mk,
      rev_rev] using! s.turn_toRay d
  exact
    have h' : ∀ x y : RayPair Y, x.1 = y.1 →
        ∃ n, (⇑(Equiv.sigmaCongrRight s.predecessor))^[n] x = y := by
      rintro ⟨i,a⟩ ⟨j,b⟩ (e : i = j)
      subst j
      exact
        have h' : Function.Semiconj (fun e : Ray Y i => (⟨i,e⟩ : RayPair Y))
            (s.predecessor i) (Equiv.sigmaCongrRight s.predecessor) :=
          fun _ => rfl
        let ⟨n,hn⟩ := s.iterate_pred a b
        ⟨n,((h'.iterate_right n) a).symm.trans (congrArg _ hn)⟩
    let ⟨n,hn⟩ := h' (toRay d) (toRay e) he
    ⟨n,toRay_inj (((h.iterate_right n) d).trans hn)⟩

abbrev Orbit (s : Seed Y) := Quotient (Equiv.Perm.SameCycle.setoid s.step)
def nFaces (s : Seed Y) := Nat.card s.Orbit

def orbitIndex (s : Seed Y) : s.Orbit ≃ Fin s.nFaces :=
  letI := Fintype.ofFinite s.Orbit
  Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)

def face (d : D Y) := s.orbitIndex (Quotient.mk _ d)

theorem face_step (d : D Y) : s.face (s.step d) = s.face d := by
  apply congrArg s.orbitIndex
  exact Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _))

theorem cycle_faces (d e : D Y) (h : s.face d = s.face e) :
    ∃ n : ℕ, (⇑s.step)^[n] d = e := by
  have he : s.step.SameCycle d e := Quotient.eq.mp (s.orbitIndex.injective h)
  simpa only [Equiv.Perm.coe_pow] using he.exists_nat_pow_eq
end Seed
end T22.FaceDraw
