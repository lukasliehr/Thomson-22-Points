import T22.PriceColumns
import T22.PriceWeighted
import CAP.Enum.ListSound
import CAP.Core.PackedLemmas

/-! The same degree-seven ratio table is shared across all meshes.
A signed floor uses the extra unit of rounding for a negative multiplier. -/
noncomputable section
namespace T22.Price.Lanes
open T22.Price.Basis Finset CAP CAP.Enum
abbrev Order := Fin 7
abbrev Row := Fin 512
abbrev Segment := Fin 32

structure Box where
  lo : ℤ
  hi : ℤ
  q : ℕ
  p : Order → ℕ

def lo (b : Box) := b.lo
def hi (b : Box) := b.hi
def q (b : Box) := b.q
def p (b : Box) := b.p

def idx {n : ℕ} [NeZero n] (i : ℕ) : Fin n := ⟨i%n, Nat.mod_lt _ (NeZero.pos n)⟩

def reduce {R : Type} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : R :=
  Nat.rec (motive := fun _ => R) 0 (fun i s => s + f i) n

theorem reduce_spec {R : Type} [AddCommMonoid R] (f : ℕ → R) : ∀ n, reduce f n = ∑ j ∈ range n, f j
  | 0 => by simp [reduce]
  | n+1 => (congrArg (· + f n) (reduce_spec f n)).trans (sum_range_succ f n).symm

def add {R : Type} [AddCommMonoid R] {n : ℕ} [NeZero n] (f : Fin n → R) : R :=
  reduce (fun i => f (idx i)) n

theorem add_spec {R : Type} [AddCommMonoid R] {n : ℕ} [NeZero n] (f : Fin n → R) :
    add f = ∑ i, f i :=
  (reduce_spec (fun i => f (idx i)) n).trans
    ((Fin.sum_univ_eq_sum_range _ n).symm.trans
      (sum_congr rfl fun i _ => congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))))

def every {n : ℕ} [NeZero n] (f : Fin n → Bool) : Bool := allBelow (fun i => f (idx i)) n

theorem every_spec {n : ℕ} [NeZero n] {f : Fin n → Bool} (h : every f = true) (i : Fin n) :
    f i = true := by
  simpa only [idx, Nat.mod_eq_of_lt i.isLt] using (allBelow_iff _ _).mp h i.val i.isLt

def fits (c : ℕ) : Bool :=
  Nat.blt c (1 <<< (64*512)) &&
  Nat.beq (c &&& ((2^64-2^29) * ones 64 512)) 0

theorem fits_spec (c : ℕ) (h : fits c = true) :
    packSum 64 512 (slot 64 c) = c ∧ ∀ j, j < 512 → slot 64 c j < 2^29 :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  let e : packSum 64 512 (slot 64 c) = c :=
    packSum_slot 64 512 c (by simpa only [Nat.one_shiftLeft] using Nat.blt_eq.mp h1)
  ⟨e, slots_lt_of_and_hi 64 29 512 (slot 64 c) (by decide) (fun _ _ => slot_lt _ _ _)
    (by rw [e, ← ones_eq _ _ (by decide)]; exact Nat.eq_of_beq_eq_true h2)⟩

def val (c : ℕ) (j : Row) : ℤ := (slot 64 c j : ℤ) - 2^28

def cut (b : Box) (s : ℕ) : ℤ := 32*lo b + s*(hi b-lo b)
def left (b : Box) (s : Segment) := cut b s.val
def right (b : Box) (s : Segment) := cut b (s.val+1)

def row (s : Segment) (j : J) : Row := ⟨16*s.val + j.val, by omega⟩
def p' (b : Box) (s : Segment) (j : J) (i : Order) : ℤ := val (p b i) (row s j)
def q' (b : Box) (s : Segment) (j : J) : ℤ := val (q b) (row s j)

def testRow (b : Box) (s : Segment) (j : J) : Bool :=
  let a := left b s
  let c := right b s
  let d := den a c j
  decide (0 < d) && decide (q' b s j * d ≤ 2^26 * num a c 0 j) &&
    every (fun i : Order =>
      let u := 2^26 * num a c (i.val+1) j
      decide (p' b s j i * d ≤ u) && decide (u ≤ (p' b s j i+1) * d))


def verify (b : Box) : Bool := every fun s => every (testRow b s)
def sizes (b : Box) := fits b.q && every (fun i => fits (b.p i))

structure Good (b : Box) : Prop where
  sized : sizes b = true
  checked : verify b = true

variable {b : Box}
theorem rows (hb : Good b) (s : Segment) (j : J) : testRow b s j = true :=
  every_spec (every_spec hb.checked s) j

theorem den_pos (hb : Good b) (s : Segment) (j : J) :
    0 < den (left b s) (right b s) j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows hb s j)).1).1

theorem base_low (hb : Good b) (s : Segment) (j : J) :
    q' b s j * den (left b s) (right b s) j ≤ 2^26 * num (left b s) (right b s) 0 j :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (rows hb s j)).1).2

theorem bounds (hb : Good b) (s : Segment) (j : J) (i : Order) :
    p' b s j i * den (left b s) (right b s) j ≤
      2^26 * num (left b s) (right b s) (i.val+1) j ∧
    2^26 * num (left b s) (right b s) (i.val+1) j ≤
      (p' b s j i+1) * den (left b s) (right b s) j :=
  let ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp
    (every_spec (Bool.and_eq_true_iff.mp (rows hb s j)).2 i)
  ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

theorem common_pos : (0:ℝ) < common := by norm_num [common, grid]

theorem combine {x y r : ℝ} (f : Column) (h : ev x y f = common*r) :
    (∑ j : J, (wt x y j / common) * (f j:ℝ)) = r :=
  calc
    _ = ev x y f / common := by simp only [ev, sum_div, div_mul_eq_mul_div]
    _ = _ := by rw [h, mul_div_cancel_left₀ _ common_pos.ne']

def degree (i : Order) : ℕ := i.val+1

def segmentTable (hb : Good b) (s : Segment) {r x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y = 1)
    (hr : left b s*x + right b s*y = grid*r) :
    Table degree r (p' b s) (q' b s) where
  w j := wt x y j / common
  d j := den (left b s) (right b s) j
  b j := num (left b s) (right b s) 0 j
  c j i := num (left b s) (right b s) (i.val+1) j
  w_nonneg j := div_nonneg (mul_nonneg (pow_nonneg hx _) (pow_nonneg hy _)) common_pos.le
  d_pos j := by exact_mod_cast den_pos hb s j
  den := combine _ (ev_den hs hr)
  base := combine _ ((ev_base hs (left b s) (right b s)).trans (mul_one _).symm)
  num i := combine _ (ev_num hs hr i)
  base_lo j := by exact_mod_cast base_low hb s j
  lo j i := by exact_mod_cast (bounds hb s j i).1
  hi j i := by exact_mod_cast (bounds hb s j i).2

theorem barycentric {a b r : ℝ} (ha : a ≤ r) (hb : r ≤ b) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y = 1 ∧ a*x+b*y = r :=
  (ha.trans hb).eq_or_lt.elim
    (fun h => ⟨1,0, zero_le_one, le_rfl, add_zero _, by rw [mul_zero, add_zero, mul_one,
      ha.antisymm (hb.trans_eq h.symm)]⟩)
    (fun h =>
      let hp := (sub_pos.mpr h).ne'
      ⟨(b-r)/(b-a), (r-a)/(b-a),
        div_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h.le),
        div_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h.le),
        by rw [← add_div, div_eq_iff hp]; ring,
        by rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hp]; ring⟩)

theorem locate (b : Box) (z : ℝ) (hl : (cut b 0:ℝ) ≤ z) :
    ∀ n : ℕ, z ≤ cut b (n+1) → ∃ i, i ≤ n ∧ (cut b i:ℝ) ≤ z ∧ z ≤ cut b (i+1)
  | 0, hu => ⟨0,le_rfl,hl,hu⟩
  | n+1, hu =>
    (le_total z (cut b (n+1))).elim
      (fun h => let ⟨j,hj,lo',hi'⟩ := locate b z hl n h
                ⟨j,hj.trans (Nat.le_succ n),lo',hi'⟩)
      (fun h => ⟨n+1, le_rfl, h, hu⟩)

def inBox (b : Box) (r : ℝ) : Prop := (cut b 0:ℝ) ≤ grid*r ∧ grid*r ≤ cut b 32

theorem covered {b : Box} (hb : Good b) {r : ℝ} (h : inBox b r) :
    ∃ s, Nonempty (Table degree r (p' b s) (q' b s)) :=
  let ⟨i,hi,hl,hu⟩ := locate b _ h.1 31 h.2
  let ⟨_,_,hx,hy,hs,hr⟩ := barycentric hl hu
  ⟨⟨i,Nat.lt_succ_of_le hi⟩, ⟨segmentTable hb ⟨i,Nat.lt_succ_of_le hi⟩ hx hy hs hr⟩⟩

end T22.Price.Lanes
