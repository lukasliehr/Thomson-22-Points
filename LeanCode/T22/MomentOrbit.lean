import T22.MomentBank
import T22.MomentRelabel

/-! Generic reduction from all labelled inequalities to representatives. -/
noncomputable section
namespace T22.Moment
open Endgame Census Rank.Labels

structure Seed (r : Row) where
  key : Fin r.rules.length
  result : Checked

def Seed.rule {r : Row} (a : Seed r) := r.rules[a.key]

def Normalizes {r : Row} (s : List (Seed r)) (d : Condition) :=
  ∃ a ∈ s, ∃ σ : Equiv.Perm Vertex, Iso (graph r) (graph r) σ ∧ Matches r σ a.rule d

def Covers {r : Row} (s : List (Seed r)) (ds : List Condition) :=
  ∀ d ∈ ds, Normalizes s d

variable {r : Row} {s : List (Seed r)} {d : Condition} {ds : List Condition}

theorem Covers.cons (hd : Normalizes s d) (ht : Covers s ds) : Covers s (d::ds) :=
  fun _ hx => (List.mem_cons.mp hx).elim (fun e => e.symm ▸ hd) (ht _)

theorem Covers.nil : Covers s [] := fun _ h => (List.not_mem_nil h).elim

theorem take_image (i j : ℕ) (hi : i < s.length) (hj : j < r.rules.length)
    (σ : Equiv.Perm Vertex) (hg : Iso (graph r) (graph r) σ)
    (e : Matches r σ s[i].rule r.rules[j]) : Normalizes s r.rules[j] :=
  ⟨s[i], List.getElem_mem hi, σ,hg,e⟩

theorem take_base (i : ℕ) (hi : i < s.length) : Normalizes s s[i].rule :=
  ⟨s[i],List.getElem_mem hi,Equiv.refl _,fun _ _ => rfl,
    List.Perm.refl _,List.Perm.refl _, List.Perm.refl _,rfl⟩

end T22.Moment
