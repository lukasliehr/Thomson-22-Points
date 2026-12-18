import T22.PriceCapLeaf
import T22.LocalMeshStage

/-! The new conditional certificates may use a lower bound of 55
contacts. The same chart prefix and all older forest roots still apply. -/
noncomputable section
namespace T22.Price.Chart.Cap
open CAP CAP.Enum Stages
open Forest

def Window (src dst a b : ℕ) :=
  ∀ i, a ≤ i → i < b → src.testBit i = true → dst.testBit i = false →
    MeshGate.Live 3 (Census.weak.row i) → Closed (Census.weak.row i)

variable {src dst a b c k : ℕ}

theorem base (h : MeshGate.Forest 3 src dst a b) : Window src dst a b :=
  fun i lo hi x y p _ w => Cell.exclude w.s w.c w.f w.weak (h i lo hi x y p)

theorem older (h : Ledger.Window src dst a b) : Window src dst a b :=
  base (MeshGate.full h)

theorem past (h : Trees.Window src dst a b) : Window src dst a b :=
  base (MeshGate.past h)

theorem leaf (h : Closed (Census.weak.row k))
    (e : Ledger.alone src dst a b k = true) : Window src dst a b :=
  fun i l u ha hb _ =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact r.symm ▸ h

theorem append (x : Window src dst a b) (y : Window src dst b c) : Window src dst a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

variable {f d e i : ℕ} {Y : Config}

theorem advance (h : Window src dst 0 Census.weak.size)
    (x : Witness Y (Census.weak.row i)) (ht : MeshGate.Live 3 (Census.weak.row i))
    (hi : i < Census.weak.size) (hs : src.testBit i = true) : dst.testBit i = true :=
  Bool.eq_true_of_not_eq_false fun bad =>
    (h i (Nat.zero_le _) hi hs bad ht Y x).not_ge x.s.bound

theorem finish (costs : Remainders)
    (b : MeshGate.Window 3 0 Census.weak.size)
    (u : Window after_charts after_cuts 0 Census.weak.size)
    (v : Window after_cuts after_deep 0 Census.weak.size)
    (w : Window after_deep after_slices 0 Census.weak.size)
    (s : Witness Y (Census.weak.row i)) (he : MeshGate.Eligible 3 (Census.weak.row i))
    (hi : i < Census.weak.size) (hd : ∀ r, Census.weak.row i ≠ Census.weak.row (Census.index r)) :
    ceiling < energy Y :=
  have ht := MeshGate.live s.s s.c s.weak s.three he
  have hg : after_global.testBit i = true := Bool.eq_true_of_not_eq_false fun bad =>
    let ⟨_,hs⟩ := Cal.Compact.valid i hi bad s.s.toValidCounts he
    (calibrated_excludes hs s.s s.c s.weak).not_ge s.s.bound
  have ha := advance (base (MeshGate.direct b)) s ht hi hg
  have hc := advance u s ht hi ha
  have hd' := advance v s ht hi hc
  have hs := advance w s ht hi hd'
  (Stages.cases hi hs hd).elim
    (fun eq =>
      have hit := (congrArg Census.weak.row eq).trans ref_label
      have r : Moment.Marked.Context Y Census.refCode := hit ▸ s.toContext
      let ⟨j,hj⟩ := first_orbit r.weak
      orbitBounds j Y r hj)
    (fun ⟨r,hr⟩ => costs i r hr Y s.toContext)

theorem exclude (h : MeshGate.Pending 3 c f d e) (costs : Remainders)
    (b : MeshGate.Window 3 0 c)
    (u : Window after_charts after_cuts 0 f)
    (v : Window after_cuts after_deep 0 d)
    (w : Window after_deep after_slices 0 e)
    (Y : Config) (q : ℕ)
    (hy : Census.State Y q) (hb : Compatible Y q) (hf : Fan Y q)
    (hn : ¬ Census.Full Y q) (hm : Census.weak.has q)
    (hd : ∀ r, q ≠ Census.weak.row (Census.index r))
    (three : Census.Three.ThreeBound Y) (he : MeshGate.Eligible 3 q)
    (hh : (∑ i, (actual Y q i).card) ≤ 10) : ceiling < energy Y :=
  let ⟨_,hi,eq⟩ := hm
  have hc : Witness Y q := ⟨⟨hy,hb,hf,hn⟩,three,hh⟩
  finish costs (MeshGate.join b h.charts) (append u (base h.cuts))
    (append v (base h.deep)) (append w (base h.slices)) (eq.symm ▸ hc) (eq.symm ▸ he) hi (eq.symm ▸ hd)

end T22.Price.Chart.Cap
#print axioms T22.Price.Chart.Cap.exclude
