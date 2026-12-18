import T22.RefOrbitRates

/-! Reassemble all transported entries. Replacing angular and pair
arguments by their original labels takes place only after averaging. -/
noncomputable section
namespace T22.WeakOrbit
open Finset

variable {l : List Local} {b : List Group} {g : Chart} {k : Fin 4} {Y : Config} {z : ℤ}

def bills (g : Chart) (b : List Group) (l : List Local) (X : Config) :=
  (b.map (Group.payment g (chargeList l) X)).sum

def income (g : Chart) (b : List Group) (X : Config) :=
  (b.map (Group.gain g X)).sum

def paid (g : Chart) (l : List Local) (X : Config) :=
  (l.map fun r => r.pay g X).sum

def expense (g : Chart) (l : List Local) (X : Config) :=
  (l.map fun r => r.total g X).sum

theorem billed (Y : Config) (h : Cover b l)
    (ha : ∀ r ∈ l, r.aligned g.word = true) :
    mean Y (paid g l) = mean Y (bills g b l) := by
  have e (r : Local) (hr : r ∈ l) :
      mean Y (r.pay g) = mean Y (fun X => (r.charges.map (Bill.demand g X)).sum) := by
    have f (i : Axis) := Bill.transported g (side r.point i) Y (r.bill i)
      (Local.validSide (ha r hr) i).2
    have v : r.pay g = fun X =>
        (r.bill 0).value g (side r.point 0) X + (r.bill 1).value g (side r.point 1) X +
        (r.bill 2).value g (side r.point 2) X := funext fun _ => Fin.sum_univ_three _
    rw [v]
    simp only [Local.charges,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
      add_zero,mean_add,f,add_assoc]
  have u := List.map_congr_left (l := l) e
  have h₀ : bills g b l = fun X => ((chargeList l).map (Bill.demand g X)).sum :=
    funext fun X => payments g X h
  rw [h₀]
  unfold paid
  simp only [chargeList,flat]
  rw [mean_list,mean_list,u]

theorem income_original (g : Chart) (Y : Config) (h : Cover b l) :
    mean Y (income g b) = mean Y (fun X => (edgeList.map (Group.raw g X)).sum) := by
  have eq (X : Config) : (edgeList.map (Group.raw g X)).sum =
      (b.map fun r => (r.inputs.map fun a => Group.raw g X a.1).sum).sum := by
    rw [← (h.edges.map (Group.raw g X)).sum_eq,edgeSources,flat]
    simp only [List.map_map,Function.comp_def]
  change mean Y (fun X => (b.map fun r => (r.inputs.map fun a =>
    Group.raw g (X ∘ sample a.2) a.1).sum).sum) = _
  simp only [eq,mean_list]
  exact congrArg List.sum (List.map_congr_left (fun r _ =>
    congrArg List.sum (List.map_congr_left fun a _ =>
      mean_move Y (fun X => Group.raw g X a.1) a.2)))

theorem expense_original (g : Chart) (Y : Config) (h : Cover b l) :
    mean Y (expense g l) = mean Y (fun X => (triList.map (Local.source g X)).sum) := by
  have eq (X : Config) : (triList.map (Local.source g X)).sum =
      (l.map fun r => (r.routes.map fun a => Local.source g X a.src).sum).sum := by
    rw [← (h.tris.map (Local.source g X)).sum_eq,triSources,flat]
    simp only [List.map_map,Function.comp_def]
  change mean Y (fun X => (l.map fun r => (r.routes.map fun a =>
    Local.source g (X ∘ sample a.g) a.src).sum).sum) = _
  simp only [eq,mean_list]
  exact congrArg List.sum (List.map_congr_left (fun r _ =>
    congrArg List.sum (List.map_congr_left fun a _ =>
      mean_move Y (fun X => Local.source g X a.src) a.g)))

def scheduled (s : List ℤ) : ℝ := (s.map wage).sum

theorem sum_pair (hy : Live k Y) (ok : validStore g.rows = true) (hw : g.word = word k)
    (hp : ∀ r ∈ b, r.accept g k z (chargeList l) = true) :
    scheduled (b.map Group.due) + mean Y (bills g b l) +
      mean Y (fun X => (b.map (Group.projected k z X)).sum) ≤ mean Y (income g b) := by
  rw [← mean_const Y (scheduled _),← mean_add,← mean_add]
  apply mean_mono
  intro σ
  have h := List.sum_le_sum (l := b) fun r hr => Group.checked ok hw (hy.shift σ) (hp r hr)
  simpa only [scheduled,bills,income,List.sum_map_add,List.map_map,Function.comp_def] using h

theorem sum_triple (hy : Live k Y) (ok : validStore g.rows = true) (hw : g.word = word k)
    (hp : ∀ r ∈ l, r.accept g k = true) :
    scheduled (l.map Local.due) + 2 * mean Y (expense g l) +
      mean Y (rimTotal l) ≤ mean Y (paid g l) := by
  rw [← mean_const Y (scheduled _),←mean_mul,← mean_add,← mean_add]
  apply mean_mono
  intro σ
  have h := List.sum_le_sum (l := l) fun r hr => Local.checked ok hw (hy.shift σ) (hp r hr)
  simpa only [scheduled,expense,rimTotal,paid,List.sum_map_add,List.map_map,
    List.sum_map_mul_left,Function.comp_def] using h

theorem bank (hy : Live k Y) (ok : validStore g.rows = true) (hw : g.word = word k)
    (hc : Cover b l) (hp : ∀ r ∈ b, r.accept g k z (chargeList l) = true)
    (ht : ∀ r ∈ l, r.accept g k = true) {s : Rates} (hs : conform s l = true)
    (hn : size k ≤ credit k b) (hz : 0 ≤ z) :
    scheduled (b.map Group.due) + scheduled (l.map Local.due) + wage z ≤
      energy Y + mean Y (overheadReal g) := by
  have hd (r : Local) (hr : r ∈ l) : r.clean = true ∧ r.aligned g.word = true :=
    Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (ht r hr)).1).1
  have h₁ := sum_pair hy ok hw hp
  have h₂ := sum_triple hy ok hw ht
  rw [billed Y hc (fun i hi => (hd i hi).2)] at h₂
  have h₃ := credit_bound hy.first hn hz
  have h₄ := rim_bound hy (fun i hi => (hd i hi).1) hs
  have h₅ : mean Y (income g b) - 2 * mean Y (expense g l) ≤ energy Y + mean Y (overheadReal g) := by
    rw [income_original g Y hc,expense_original g Y hc,←mean_mul,←mean_sub,←mean_energy Y,←mean_add]
    exact mean_mono fun σ => actual_cost g _ (hy.shift σ).s.minimal.1
  linarith only [h₁,h₂,h₃,h₄,h₅]

end T22.WeakOrbit
