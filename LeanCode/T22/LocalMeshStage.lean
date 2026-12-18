import T22.LocalMeshCount
import T22.PriceTreeLast
import T22.RefOrbitComplete
import T22.LeanCalPaid
import T22.ChartCosts

/-! Chart entry and the three forests refer to one row of the original
weak stream. The completed mesh budget and the contact budget travel
together through that row. The calibrated prefix and all four reference
orbits have already passed their independent checks. -/
noncomputable section
namespace T22.Price.MeshGate
open Stages Moment.Marked

variable {m c f d e src dst i : ℕ} {Y : Config}

theorem empty : Forest m src dst 0 0 :=
  fun i _ hi => (Nat.not_lt_zero i hi).elim

theorem advance (h : Forest m src dst 0 Census.weak.size)
    (x : Context Y (Census.weak.row i)) (ht : Live m (Census.weak.row i))
    (hi : i < Census.weak.size) (hs : src.testBit i = true) : dst.testBit i = true :=
  Bool.eq_true_of_not_eq_false fun bad =>
    (Chart.Cell.exclude x.s x.c x.f x.weak (h i (Nat.zero_le _) hi hs bad ht)).not_ge x.s.bound

theorem direct (h : Window m 0 Census.weak.size) :
    Forest m after_global after_charts 0 Census.weak.size :=
  fun j jl ju x y p =>
    let ⟨_,_,hv,ho⟩ := h j jl ju x y p
    Chart.complete Chart.Fit.accurate hv ho

theorem finish (hm3 : m ≤ 3) (costs : Remainders)
    (b : Window m 0 Census.weak.size)
    (u : Forest m after_charts after_cuts 0 Census.weak.size)
    (v : Forest m after_cuts after_deep 0 Census.weak.size)
    (w : Forest m after_deep after_slices 0 Census.weak.size)
    (s : Context Y (Census.weak.row i)) (three : Census.Three.ThreeBound Y)
    (he : Eligible m (Census.weak.row i)) (hi : i < Census.weak.size)
    (hd : ∀ r, Census.weak.row i ≠ Census.weak.row (Census.index r)) :
    ceiling < energy Y :=
  have ht := live s.s s.c s.weak three he
  have hg : after_global.testBit i = true := Bool.eq_true_of_not_eq_false fun bad =>
    let ⟨_,hs⟩ := Cal.Compact.valid i hi bad s.s.toValidCounts (mono he hm3)
    (calibrated_excludes hs s.s s.c s.weak).not_ge s.s.bound
  have ha := advance (direct b) s ht hi hg
  have hc := advance u s ht hi ha
  have ht' := advance v s ht hi hc
  have hs := advance w s ht hi ht'
  (Stages.cases hi hs hd).elim
    (fun eq =>
      have hit := (congrArg Census.weak.row eq).trans ref_label
      have r : Context Y Census.refCode := hit ▸ s
      let ⟨j,hj⟩ := first_orbit r.weak
      orbitBounds j Y r hj)
    (fun ⟨r,hr⟩ => costs i r hr Y s)

theorem exclude (hm3 : m ≤ 3) (costs : Remainders)
    (b : Window m 0 Census.weak.size)
    (u : Forest m after_charts after_cuts 0 Census.weak.size)
    (v : Forest m after_cuts after_deep 0 Census.weak.size)
    (w : Forest m after_deep after_slices 0 Census.weak.size)
    (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r))
    (three : Census.Three.ThreeBound Y) (he : Eligible m q) : ceiling < energy Y :=
  let ⟨_,hi,eq⟩ := hm
  finish hm3 costs b u v w (eq.symm ▸ (show Context Y q from ⟨hy,hb,hf,hn⟩)) three
    (eq.symm ▸ he) hi (eq.symm ▸ hd)

/-- An unprocessed suffix needs only receipts on rows that could be live. -/
structure Pending (m c f d e : ℕ) : Prop where
  charts : Window m c Census.weak.size
  cuts : Forest m after_charts after_cuts f Census.weak.size
  deep : Forest m after_cuts after_deep d Census.weak.size
  slices : Forest m after_deep after_slices e Census.weak.size

theorem Pending.raw (a : Chart.Book.From c) (b : Trees.Due Trees.cuts f)
    (h : Trees.Due Trees.deep d) (k : Trees.Due Trees.slices e) : Pending m c f d e :=
  ⟨wrap (Trim.base a),past (Trees.cutsOpen b),past (Trees.deepOpen h),past (Trees.slicesOpen k)⟩

theorem end_of_stream : Pending m 16060 16060 16060 16060 :=
  Pending.raw Trees.charts_end Trees.cuts_end Trees.deep_end Trees.slices_end

theorem Pending.exclude (h : Pending m c f d e) (hm3 : m ≤ 3) (costs : Remainders)
    (b : Window m 0 c) (u : Forest m after_charts after_cuts 0 f)
    (v : Forest m after_cuts after_deep 0 d) (w : Forest m after_deep after_slices 0 e)
    (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r))
    (three : Census.Three.ThreeBound Y) (he : Eligible m q) : ceiling < energy Y :=
  MeshGate.exclude hm3 costs (join b h.charts) (append u h.cuts) (append v h.deep) (append w h.slices)
    Y q hy hb hf hn hm hd three he

end T22.Price.MeshGate
#print axioms T22.Price.MeshGate.exclude
#print axioms T22.Price.MeshGate.Pending.exclude
#print axioms T22.Price.MeshGate.end_of_stream
