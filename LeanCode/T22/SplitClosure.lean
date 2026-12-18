import T22.SplitIso
import T22.SplitReduce

/-! A verified finite completion of the census. A parent may use any
complete cyclic link, in either orientation. References to a checked
child use one simultaneous relabelling and leave the previous checks
available to all other parents. -/
noncomputable section
namespace T22.Split
open Layers
open Drawing (Eligible Atlas)
open Rank.Labels
open CAP.Enum

def Matches (q : Graph) :=
  ∃ t, Census.afterScalar t ∧ ∃ σ, Census.Iso q t σ

def Endpoints (q : Graph) := Survives q → Matches q

inductive Verified : ℕ → Graph → Prop where
  | endRow {g : Graph} (h : Endpoints g) : Verified 22 g
  | grow {g n : ℕ} (hn : n < 22) (rs : List Ring)
      (order : allRings g n rs (fun _ _ => true) = true)
      (targets : Graph → Prop) (next : ∀ t, targets t → Verified (n+1) t)
      (children : ∀ (i : Vertex) (R : Ring), i.val < n → rs[i.val]? = some R →
        ∀ s r, s+2 ≤ r → r < R.d → ¬ (s = 0 ∧ r+1 = R.d) →
          ∃ t, Same (newEdge g n i R s r) (edge t) ∧ targets t) : Verified n g

variable {k n q g : ℕ} {H : AdjTable} {source : List Graph}

theorem next_member {rs : List Ring} (ok : allRings q n rs (fun _ _ => true) = true)
    (i : Vertex) (hi : i.val < n) :
    ∃ R, rs[i.val]? = some R ∧ checkLink q n i R = true :=
  have h := (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp ok).2 i.val hi
  have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  match y : rs[i.val]? with
  | none => False.elim (by simp [y] at h)
  | some R => ⟨R,rfl,by simpa only [y,e,Bool.and_true] using h⟩

theorem pick {rs : List Ring} {i : Vertex} {R : Ring} {u v : Vertex} {C : Vertex → Bool}
    (hn : n < 22) (ok : allRings q n rs (fun _ _ => true) = true)
    (hr : checkLink q n i R = true) (cut : ActiveCut (edge q) i u v C)
    (graphs : ∀ c, Same (detached (edge q) n i u v C c) H) :
    ∃ s r, s+2 ≤ r ∧ r < R.d ∧ ¬(s=0 ∧ r+1=R.d) ∧ Same (newEdge q n i R s r) H :=
  have hc := (links_ok hn (Decode.sound (Bool.and_eq_true_iff.mp ok).1) hr).1
  have a := (Bool.and_eq_true_iff.mp hc).1
  have t := (Bool.and_eq_true_iff.mp a).1
  have hcard := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp t).2
  let p := R.order.perm (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
  have link : Link (edge q) i R.d p :=
    ⟨hcard.trans hn, fun j => (congrArg (· = true)
      (eq_of_beq (allV_sound (Bool.and_eq_true_iff.mp a).2 j))).to_iff.trans Nat.blt_eq.to_iff,
      (allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp hc).2⟩
  convert_cut (R := R) link (fun _ => rfl) cut graphs

theorem transfer {X Y Z : AdjTable} (h₁ : Same X Y) (h₂ : Same X Z) : Same Y Z :=
  let ⟨p,hp⟩ := h₁
  let ⟨j,hj⟩ := h₂
  ⟨p.symm.trans j,fun a d => by simpa only [Equiv.trans_apply,p.apply_symm_apply]
    using (hp (p.symm a) (p.symm d)).symm.trans (hj (p.symm a) (p.symm d))⟩

theorem Verified.advance (hc : Verified n q) (hn : n < 22)
    (hs : Prefix n q → SplitOf q n H) :
    ∃ t, Same (edge t) H ∧ Verified (n+1) t :=
  match hc with
  | .endRow _ => False.elim ((lt_irrefl _) hn)
  | .grow _ _ order _ next children =>
    let ⟨i,_,_,_,hi,cut,graphs⟩ := hs (active hn order)
    let ⟨R,hm,hr⟩ := next_member order i hi
    let ⟨s,r,a,b,c,same⟩ := pick hn order hr cut graphs
    let ⟨t,eq,h⟩ := children i R hi hm s r a b c
    ⟨t,transfer eq same,next t h⟩

theorem enter (cover : Covers k source) (closed : ∀ q ∈ source, Verified k q)
    (e : k = n) (der : Stack n H) : ∃ t, Same (edge t) H ∧ Verified n t :=
  have t : Stack k H := e.symm ▸ der
  let ⟨g,hg,a⟩ := cover _ t
  ⟨g,a,e ▸ closed g hg⟩

theorem traverse (cover : Covers k source) (closed : ∀ q ∈ source, Verified k q)
    (bound : 6 ≤ k) (der : Stack n H) (lo : k ≤ n) (hi : n ≤ 22) :
    ∃ t, Same (edge t) H ∧ Verified n t := by
  induction der with
  | oct h => exact enter cover closed (le_antisymm lo bound) (.oct h)
  | @contract n H u v a b c size prev ih =>
    exact if x : k ≤ n then
      let ⟨g,hg,checked⟩ := ih x (by omega)
      checked.advance hi (fun hp => c.inverse_split hi size hg hp)
    else enter cover closed (by omega) (.contract c size prev)

end T22.Split
