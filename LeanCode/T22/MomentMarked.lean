import T22.MomentLocalizers
import T22.MomentWeakFit

/-! The same row, nonempty marking, fan orientation, contact budget
and cut hypotheses travel through every relabelling. Only the sparse
coefficient comparison and the polynomial identity are requested for an
original test. There is no unproved nonnegativity assertion on its
matrix weights or interval assumption on its moment variables. -/
noncomputable section
namespace T22.Moment.Marked
open Endgame Census T22.Moment.Interval

structure Factor (q : ℕ) where
  n : ℕ
  rank : ℕ
  kernel : Kernel n
  raw : Fin n → Fin rank → ℤ
  feature : Config → Fin n → ℝ
  weight : Rule q

def Factor.block {q : ℕ} (bits w : ℕ) (f : Factor q) : Block where
  n := f.n
  rank := f.rank
  bits := bits
  k := f.kernel
  factor := f.raw
  feature := f.feature
  weight Y := f.weight.eval w Y

structure Table (q : ℕ) where
  blocks : List (Factor q)
  terms : ℕ → Monomial
  constant : ℝ
  residual : ℕ → ℝ

def Table.data {r : Row} (a : Prescription r) (t : Table (graph r)) :
    Prescription.Data where
  blocks := t.blocks.map (Factor.block a.bits a.word)
  terms i := (t.terms i).term a.word
  constant := t.constant
  residual := t.residual

variable {r : Row} {Y : Config}

def Identity (a : Prescription r) (t : Table (graph r)) (Y : Config) : Prop :=
  Transform.net a (t.data a).blocks Y - penalty a.source.rule (marking r.mesh Y)
      a.p a.q / 2^(2*a.bits) =
    t.constant + dot t.residual ((a.sheet (t.data a)).moment Y) 1 a.source.result.receipt.parts

def Statements : Prop :=
  ∀ r, ∀ a ∈ plans r, ∃ t : Table (graph r), Valid a.source.result.receipt (a.sheet (t.data a)) ∧
    ∀ Y, Context Y (graph r) → Holds (marking r.mesh Y) a.source.rule → Identity a t Y

theorem setup (a : Prescription r) (h : Context Y (graph r))
    (hc : Holds (marking r.mesh Y) a.source.rule) (k : Fin a.members.samples.n) :
    Setup (Y ∘ a.members.samples.order k) (graph r) a.word :=
  ⟨h.relabel (a.members.stable k).1,a.covers h.s h.c.gaps hc k⟩

theorem solved (hp : Supports) (h : Statements)
    (a : Prescription r) (ha : a ∈ plans r) (hy : Context Y (graph r))
    (hc : Holds (marking r.mesh Y) a.source.rule) : ceiling < energy Y :=
  let ⟨t,hv,he⟩ := h r a ha
  have ht := setup a hy hc
  have hm : Model a.source.rule (marking r.mesh Y) a.source.result.receipt (a.sheet (t.data a)) Y :=
    ⟨fun k => (ht k).domain,fun i k hk => (t.terms i).fits (ht k) hk,
      fun k _ hB =>
        let ⟨f,_,e⟩ := List.mem_map.mp hB
        e ▸ f.weight.nonneg (ht k) hp,
      (congrArg (· - _) (price_net ha (t.data a) Y)).trans (he Y hy hc)⟩
  comparison a.source.result.valid hv hy.s.minimal.1 hc hm

theorem exclude (hp : Supports) (h : Statements) (hy : Context Y (graph r)) :
    ceiling < energy Y :=
  have hr := realizes (r := r) hy.s hy.weak
  let ⟨c,hc,he⟩ := hits (r := r) hr
  let ⟨s,hs,σ,hg,hm⟩ := reuse r c hc
  have ht : s ∈ (plans r).map Prescription.source := (bind_orig r).symm ▸ hs
  let ⟨a,ha,eq⟩ := List.mem_map.mp ht
  have hbase : Holds (marking r.mesh (Y ∘ σ)) a.source.rule :=
    eq.symm ▸ hm.pull he
  have e : congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
  (solved hp h a ha (hy.relabel hg) hbase).trans_eq (energy_congruent e)

def Checks : Prop := (∀ p, Weak.Model.Accurate p) ∧ Statements

theorem reject (h : Checks) (r : Row) (s : State Y (weak.row (index r)))
    (hB : Price.Compatible Y (weak.row (index r))) (f : Price.Fan Y (weak.row (index r)))
    (hn : ¬ Full Y (weak.row (index r))) : False :=
  have c : Context Y (graph r) :=
    (finalRecord r).2.1 ▸ (show Context Y (weak.row (index r)) from ⟨s,hB,f,hn⟩)
  (exclude (r := r) (Theta.Inserted.supports h.1) h.2 c).not_ge s.bound

end T22.Moment.Marked
