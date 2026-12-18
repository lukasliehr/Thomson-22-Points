import T22.SplitLaneDirect
import T22.SplitStarPlan
import T22.SplitTerminal

/-! The terminal flat bank may contain both scalar rejections and
genuine scalar survivors. A survivor is linked to the original pool
by its whole adjacency matrix and a checked permutation. -/
noncomputable section
namespace T22.Split.Late
open Layers CAP T22.Rank.Labels

def agree (q p : ℕ) : Bool :=
  match Census.pools[Terminal.poolRef p]? with
  | none => false
  | some b =>
    let k := Terminal.rowRef p
    Nat.blt k b.size &&
      Stars.compare (matrix q) (matrix (decorate (b.row k))) (Terminal.relabel p)

def decideRow (q p : ℕ) :=
  if Nat.beq p 0 then Lanes.quick q else agree q p

def test (a : Flat) : ℕ → ℕ → List Nat → Bool
  | k,h,[] => Nat.beq k h
  | k,h,p::l => use (a.row k) (fun q => decideRow q p) && test a (Nat.succ k) h l

variable {q p k hi : ℕ} {a : Flat} {xs : List Nat}

theorem agree_ok (hq : layout q = true) (h : agree q p = true) : Matches q :=
  match e : Census.pools[Terminal.poolRef p]? with
  | none => False.elim (by simp [agree,e] at h)
  | some b =>
    let k := Terminal.rowRef p
    have ok : (Nat.blt k b.size &&
        Stars.compare (matrix q) (matrix (decorate (b.row k))) (Terminal.relabel p)) = true := by
      simpa only [agree,e] using h
    let ⟨bd,c⟩ := Bool.and_eq_true_iff.mp ok
    let ⟨pv,matchMatrix⟩ := Stars.compare_ok c
    let ⟨σ,t⟩ := route_perm _ _ (matrix (decorate (b.row k))) pv
    have same (i j) : edge q i j = edge (b.row k) (σ i) (σ j) := by
      rw [← layout_bit hq,matchMatrix,t,layout_bit (decorated_layout _),Terminal.decorate_edges]
    ⟨b.row k,⟨b,List.mem_of_getElem? e,k,Nat.blt_eq.mp bd,rfl⟩,σ.symm,fun i j =>
      by rw [same,σ.apply_symm_apply,σ.apply_symm_apply]⟩

theorem endpoint (hq : layout q = true) (h : decideRow q p = true) : ExactEndpoint 8 q := by
  unfold decideRow at h
  split at h
  · exact Lanes.reject_ok hq ((Lanes.quick_eq q).symm.trans h)
  · exact fun _ _ => agree_ok hq h

theorem checked (h : test a k hi xs = true) : Rejected a k hi := by
  induction xs generalizing k with
  | nil =>
    have e : k = hi := Nat.beq_eq.mp h
    exact fun _ _ _ => False.elim (by omega)
  | cons p l ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    rw [use_eq] at u
    exact fun j lo up => if e : k = j then
      e ▸ endpoint (decorated_layout (a.key k)) u
    else ih v j (by omega) up

end T22.Split.Late
#print axioms T22.Split.Late.checked
