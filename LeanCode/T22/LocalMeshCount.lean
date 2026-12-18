import T22.PriceTree
import T22.FaceBudget

/-! Count the degrees of the completed triangulation in the label order
of the weak stream. The contact graph in Trim.Live is a separate graph.
The original bit masks and interval lengths still determine every row due. -/
noncomputable section
namespace T22.Price.MeshGate
open Finset Rank.Labels CAP CAP.Enum Stages

def level (q d : ℕ) := (univ.filter fun i => Rank.degree q i = d).card

def Eligible (m q : ℕ) : Prop :=
  (∀ i, Rank.degree q i ≤ 7) ∧ level q 4 + level q 7 ≤ m

def Live (m q : ℕ) : Prop := Trim.Live q ∧ Eligible m q

variable {q m g : ℕ} {T : Drawing.Atlas} {σ : Equiv.Perm Vertex}

theorem from_atlas (he : Drawing.Eligible T q) (cap : ∀ i, T.degree i ≤ 7)
    (count : T.fours + (univ.filter fun i => T.degree i = 7).card ≤ m) :
    Eligible m q := by
  simp only [Eligible,level,he.encode.degree]
  exact ⟨cap,count⟩

theorem relabel (he : Eligible m q) (h : Census.Iso q g σ) : Eligible m g :=
  have eq (d : ℕ) : level g d = level q d := by
    have h' := Equiv.sum_comp σ (fun i => if Rank.degree q i = d then (1:ℕ) else 0)
    simpa only [level,h.deg,sum_boole,Nat.cast_id] using h'
  ⟨fun i => (h.deg i).trans_le (he.1 _), by rw [eq,eq]; exact he.2⟩

theorem of_relabel (he : Drawing.Eligible T q) (cap : ∀ i, T.degree i ≤ 7)
    (count : T.fours + (univ.filter fun i => T.degree i = 7).card ≤ m)
    (h : Census.Iso q g σ) : Eligible m g :=
  relabel (from_atlas he cap count) h

theorem live {Y : Config} (hs : Census.State Y q) (hc : Compatible Y q) (hn : ¬Census.Full Y q)
    (ht : Census.Three.ThreeBound Y) (he : Eligible m q) : Live m q :=
  ⟨⟨Y,hs,hc,hn,ht⟩,he⟩

theorem mono {n : ℕ} (he : Eligible m q) (hm : m ≤ n) : Eligible n q :=
  ⟨he.1,he.2.trans hm⟩

/-- One scan. A degree larger than seven alone forces the count over budget. -/
def score (m d : ℕ) : ℕ :=
  if Nat.blt 7 d then m+1 else (Nat.beq d 4).toNat + (Nat.beq d 7).toNat

def count (m q : ℕ) := Lanes.add fun i : Vertex => score m (Speed.degree q i)
def skip (m q : ℕ) : Bool := Nat.blt q (Nat.shiftLeft 1 234) && Nat.blt m (count m q)

theorem score_eq (m d : ℕ) (hd : d ≤ 7) :
    score m d = (if d=4 then 1 else 0) + (if d=7 then 1 else 0) := by
  have h₀ : Nat.blt 7 d = false := Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp hd.not_gt)
  have eq (n : ℕ) : (Nat.beq d n).toNat = if d=n then 1 else 0 := by
    by_cases h : d=n
    · simp [h]
    · simp [h,Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)]
  simp only [score,h₀,Bool.false_eq_true,if_false,eq]

theorem count_eq (h : q < 2^234) (cap : ∀ i, Rank.degree q i ≤ 7) :
    count m q = level q 4 + level q 7 := by
  simp only [count,Lanes.add_spec,Speed.degree_eq h,score_eq m _ (cap _),
    sum_add_distrib,sum_boole,Nat.cast_id,level]

theorem reject (e : skip m q = true) : ¬ Eligible m q :=
  fun h =>
    let ⟨b,c⟩ := Bool.and_eq_true_iff.mp e
    have bound := (Nat.blt_eq.mp b).trans_eq (Nat.one_shiftLeft _)
    (Nat.blt_eq.mp c).not_ge ((count_eq bound h.1).trans_le h.2)

/-- First-chart receipts. -/
def Window (m a b : ℕ) :=
  ∀ i, a ≤ i → i < b → after_global.testBit i = true → after_charts.testBit i = false →
    Live m (Census.weak.row i) → Chart.Book.Receipt i

/-- Closed charts after any number of cuts. -/
def Forest (m src dst a b : ℕ) :=
  ∀ i, a ≤ i → i < b → src.testBit i = true → dst.testBit i = false →
    Live m (Census.weak.row i) → Chart.Cell.Closed (Census.weak.row i) Chart.Cell.start

variable {src dst a b c k : ℕ}

theorem wrap (h : Trim.Window a b) : Window m a b :=
  fun i l u x y ht => h i l u x y ht.1

theorem past (h : Trees.Window src dst a b) : Forest m src dst a b :=
  fun i l u x y ht => h i l u x y ht.1

theorem full (h : Chart.Forest.Ledger.Window src dst a b) : Forest m src dst a b :=
  past (Trees.past h)

theorem join (x : Window m a b) (y : Window m b c) : Window m a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

theorem append (x : Forest m src dst a b) (y : Forest m src dst b c) :
    Forest m src dst a c :=
  fun i hi hj => if e : i < b then x i hi e else y i (le_of_not_gt e) hj

theorem cut (h : ¬ Eligible m (Census.weak.row k))
    (e : Chart.Forest.Ledger.alone src dst a b k = true) : Forest m src dst a b :=
  fun i l u ha hb p =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact (h (r ▸ p.2)).elim

theorem fast (h : ¬ Eligible m (Census.weak.row k))
    (e : Chart.Book.alone a b k = true) : Window m a b :=
  fun i l u ha hb p =>
    have r := (allBelow_iff _ _).mp e (i-a) (by omega)
    by
      simp only [Nat.add_sub_of_le l,ha,hb,Bool.not_true,Bool.false_or,Nat.beq_eq] at r
      exact (h (r ▸ p.2)).elim

theorem Window.lower {n : ℕ} (h : Window n a b) (hm : m ≤ n) : Window m a b :=
  fun i l u x y ht => h i l u x y ⟨ht.1,mono ht.2 hm⟩

theorem Forest.lower {n : ℕ} (h : Forest n src dst a b) (hm : m ≤ n) :
    Forest m src dst a b :=
  fun i l u x y ht => h i l u x y ⟨ht.1,mono ht.2 hm⟩

end T22.Price.MeshGate
