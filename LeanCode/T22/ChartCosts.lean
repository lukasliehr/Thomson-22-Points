import T22.ChartPending
import T22.MomentContext

/-! The last weak-contact meshes use direct marked comparisons. Their
premises keep the graph and marking that produced the covering cell. -/
noncomputable section
namespace T22.Price
open Stages Moment.Marked

def Remainders := ∀ i r, (i,r) ∈ remaining →
  ∀ Y, Context Y (Census.weak.row i) → ceiling < energy Y
def OrbitBounds := ∀ k : Fin 4, ∀ Y, Context Y Census.refCode →
  First k Y → ceiling < energy Y

structure Costs (k c : ℕ) : Prop where
  calibrated : Cal.Batch.Until k
  charts : Chart.Book.From c
  cuts : ChartPass after_charts after_cuts
  deep : ChartPass after_cuts after_deep
  slices : ChartPass after_deep after_slices
  moments : Remainders
  orbits : OrbitBounds

variable {k c : ℕ} {Y : Config} {i : ℕ}

theorem Costs.finish (h : Costs k c) (a : Cal.Batch.Window k 16060) (b : Chart.Book.Window 0 c)
    (s : Context Y (Census.weak.row i)) (hi : i < Census.weak.size)
    (hd : ∀ r, Census.weak.row i ≠ Census.weak.row (Census.index r)) :
    ceiling < energy Y :=
  have hg : after_global.testBit i = true := Bool.eq_true_of_not_eq_false fun e =>
    let ⟨_,hs⟩ := Cal.Batch.all_calibrated Cal.bank (Cal.Batch.finish a h.calibrated) i hi e
    (calibrated_excludes hs s.s s.c s.weak).not_ge s.s.bound
  have direct : ChartPass after_global after_charts := fun j hj x y =>
    let ⟨_,_,hv,ho⟩ := Chart.Book.settle b h.charts j hj x y
    Chart.complete Chart.Fit.accurate hv ho
  have ha := next direct s.s s.c s.f s.weak hi hg
  have hc := next h.cuts s.s s.c s.f s.weak hi ha
  have he := next h.deep s.s s.c s.f s.weak hi hc
  have hs := next h.slices s.s s.c s.f s.weak hi he
  (Stages.cases hi hs hd).elim
    (fun e =>
      have eq := (congrArg Census.weak.row e).trans ref_label
      have r : Context Y Census.refCode := eq ▸ s
      let ⟨j,hj⟩ := first_orbit r.weak
      h.orbits j Y r hj)
    (fun ⟨r,hr⟩ => h.moments i r hr Y s)

theorem Costs.exclude (h : Costs k c) (a : Cal.Batch.Window k 16060) (b : Chart.Book.Window 0 c)
    (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r)) : ceiling < energy Y :=
  let ⟨_,hi,e⟩ := hm
  h.finish a b (e.symm ▸ (show Context Y q from ⟨hy,hb,hf,hn⟩)) hi (e.symm ▸ hd)

#print axioms Costs.exclude
end T22.Price
