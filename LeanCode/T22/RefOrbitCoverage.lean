import T22.RefOrbitGlobal
import T22.RefMarkedIndex

/-! Packed occurrence counts check the two maps against all source
indices. A second finite check covers the bills transferred from
triangles to edges. -/
noncomputable section
namespace T22.WeakOrbit
open Finset CAP
open Moment.MarkCharge.Fast (histogram hist_eq)

def number (e : Edge) := e.1.val * 22 + e.2.val
def number3 (t : Tri) := t.1.val*484 + number t.2

theorem inj : Function.Injective number := by
  intro e f h
  unfold number at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem inj3 : Function.Injective number3 := by
  intro e f h
  unfold number3 number at h
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

def same {α : Type} (id : α → ℕ) (l r : List α) :=
  Nat.blt l.length (2^16) && Nat.blt r.length (2^16) &&
  histogram (l.map id) == histogram (r.map id)

theorem same_perm {α : Type} [DecidableEq α] {id : α → ℕ}
    (hi : Function.Injective id) (n : ℕ) (hb : ∀ a, id a < n)
    {l r : List α} (h : same id l r = true) : l.Perm r := by
  obtain ⟨h₁,he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h₁
  have ht (v : List α) : ∀ a ∈ v.map id, a < n := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact hb b
  have count (v : List α) (a : α) : (v.map id).count (id a) = v.count a := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      rw [List.map_cons,List.count_cons,List.count_cons,ih]
      simp only [beq_iff_eq,hi.eq_iff]
  have heq := ((hist_eq (ht l)).symm.trans (eq_of_beq he)).trans (hist_eq (ht r))
  have e := packSum_injective 16 n _ _
    (fun _ _ => List.count_le_length.trans_lt (by rw [List.length_map]; exact Nat.blt_eq.mp hl))
    (fun _ _ => List.count_le_length.trans_lt (by rw [List.length_map]; exact Nat.blt_eq.mp hr)) heq
  exact List.perm_iff_count.mpr fun a => (count l a).symm.trans ((e _ (hb a)).trans (count r a))

def edgeSources (b : List Group) := b.flatMap (fun r => r.inputs.map Prod.fst)
def triSources (l : List Local) := l.flatMap (fun r => r.routes.map Route.src)

def cover (b : List Group) (l : List Local) :=
  same number (edgeSources b) edgeList && same number3 (triSources l) triList &&
  (b.map Group.key == pairs) && (chargeList l).all (fun f => decide (f.key ∈ pairs))

structure Cover (b : List Group) (l : List Local) : Prop where
  edges : (edgeSources b).Perm edgeList
  tris : (triSources l).Perm triList
  keys : b.map Group.key = pairs
  bills : ∀ f ∈ chargeList l, f.key ∈ pairs

theorem covered {b : List Group} {l : List Local} (h : cover b l = true) : Cover b l :=
  let ⟨a,b'⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  let ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
  ⟨same_perm inj 484 (fun e => by unfold number; omega) u,
   same_perm inj3 10648 (fun e => by unfold number3 number; omega) v,
   eq_of_beq d, fun f hf => of_decide_eq_true (List.all_eq_true.mp b' f hf)⟩

theorem payments (g : Chart) (Y : Config) {b : List Group} {l : List Local}
    (h : Cover b l) :
    (b.map (Group.payment g (chargeList l) Y)).sum =
      ((chargeList l).map (Bill.demand g Y)).sum := by
  have hk : b.map Group.key = pairs := h.keys
  let F (e : Edge) (p : List Bill) := ((filter p e).map (Bill.demand g Y)).sum
  change (b.map (fun i => F i.key (chargeList l))).sum = _
  have E : ∀ p : List Bill, (∀ f ∈ p, f.key ∈ pairs) →
      (pairs.map fun e => F e p).sum = (p.map (Bill.demand g Y)).sum := by
    intro p
    induction p with
    | nil => simp [F,filter]
    | cons f p ih =>
      intro a
      have u := a f List.mem_cons_self
      have step (e : Edge) :
          F e (f::p) = (if e = f.key then f.demand g Y else 0) + F e p := by
        by_cases h : f.key = e
        · simp [F,filter,h]
        · simp [F,filter,h,Ne.symm h]
      simp only [step,List.sum_map_add,List.map_cons,List.sum_cons]
      rw [ih (fun f hf => a f (List.mem_cons_of_mem _ hf))]
      congr 1
      rw [← List.sum_toFinset _ (by decide +kernel : pairs.Nodup)]
      exact (sum_ite_eq' _ _ (fun _ => f.demand g Y)).trans (if_pos (List.mem_toFinset.mpr u))
  have e := E _ h.bills
  rw [← hk,List.map_map] at e
  exact e

end T22.WeakOrbit
