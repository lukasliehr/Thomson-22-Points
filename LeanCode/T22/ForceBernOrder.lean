import T22.ForceBernTransfer

/-! Reuse one Bernstein comparison under permutations of coordinates.
A discarded cell must be disjoint from the closed ordered chamber. -/
namespace T22.ForceBern
open CAP CAP.Bernstein

structure Sides where
  a : ℕ
  b : ℕ
  d : ℕ

def Sides.up (s : Sides) : Sides := ⟨s.a+s.b, 2*s.b, 2*s.d⟩
def Sides.down (s : Sides) : Sides := ⟨s.a+s.b, 2*s.a, 2*s.d⟩

def Sides.contains (s : Sides) (x u v : ℝ) : Prop :=
  0 < s.d ∧ 0 < u+v ∧ (u+v)*s.d*x = u*s.a + v*s.b

theorem Sides.up_mem {s : Sides} {x u v : ℝ} (h : s.contains x u v) :
    s.up.contains x u ((v-u)/2) :=
  ⟨Nat.mul_pos (by decide) h.1, by linarith [h.2.1],
   by simp only [up,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h.2.2]⟩

theorem Sides.down_mem {s : Sides} {x u v : ℝ} (h : s.contains x u v) :
    s.down.contains x v ((u-v)/2) :=
  ⟨Nat.mul_pos (by decide) h.1, by linarith [h.2.1],
   by simp only [down,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; linarith only [h.2.2]⟩

theorem Sides.bounds {s : Sides} {x u v : ℝ} (h : s.contains x u v) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (min s.a s.b : ℕ) ≤ (s.d:ℝ)*x ∧ (s.d:ℝ)*x ≤ (max s.a s.b : ℕ) :=
  have la : ((min s.a s.b : ℕ) : ℝ) ≤ s.a := Nat.cast_le.mpr (min_le_left _ _)
  have lb : ((min s.a s.b : ℕ) : ℝ) ≤ s.b := Nat.cast_le.mpr (min_le_right _ _)
  have ua : (s.a : ℝ) ≤ (max s.a s.b : ℕ) := Nat.cast_le.mpr (le_max_left _ _)
  have ub : (s.b : ℝ) ≤ (max s.a s.b : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
  ⟨le_of_mul_le_mul_left (by linarith only [h.2.2, mul_le_mul_of_nonneg_left la hu,
       mul_le_mul_of_nonneg_left lb hv]) h.2.1,
   le_of_mul_le_mul_left (by linarith only [h.2.2, mul_le_mul_of_nonneg_left ua hu,
       mul_le_mul_of_nonneg_left ub hv]) h.2.1⟩

abbrev Cell := ℕ → Sides
def whole : Cell := fun _ => ⟨0,1,1⟩
def next (f : Cell) (a side : ℕ) : Cell :=
  fun i => if i = min a 2 then if side = 0 then (f i).up else (f i).down else f i

def Inside (f : Cell) (x u v : ℕ → ℝ) := ∀ i, (f i).contains (x i) (u i) (v i)
theorem Inside.up {f : Cell} {x u v : ℕ → ℝ} (h : Inside f x u v) (a : ℕ) :
    Inside (next f a 0) x u (updR v (min a 2) ((v (min a 2)-u (min a 2))/2)) :=
  fun i => if e : i = min a 2 then
    by subst i; simp only [next,updR_self]; exact Sides.up_mem (h (min a 2))
    else by simp only [next,if_neg e,updR_ne _ _ _ _ e]; exact h _

theorem Inside.down {f : Cell} {x u v : ℕ → ℝ} (h : Inside f x u v) (a : ℕ) :
    Inside (next f a 1) x (updR u (min a 2) (v (min a 2)))
      (updR v (min a 2) ((u (min a 2)-v (min a 2))/2)) :=
  fun i => if e : i = min a 2 then
    by subst i; simp only [next,updR_self,if_neg one_ne_zero]; exact Sides.down_mem (h (min a 2))
    else by simp only [next,if_neg e,updR_ne _ _ _ _ e]; exact h _

def Separated (s t : Sides) : Prop := max t.a t.b * s.d < min s.a s.b * t.d

instance (s t : Sides) : Decidable (Separated s t) := by unfold Separated; infer_instance

theorem separated {f : Cell} {x u v : ℕ → ℝ} {i j : ℕ} (h : Inside f x u v)
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a) (hsep : Separated (f i) (f j)) :
    x j < x i :=
  have hz : ((max (f j).a (f j).b : ℕ):ℝ) * (f i).d <
      ((min (f i).a (f i).b : ℕ):ℝ) * (f j).d := by exact_mod_cast hsep
  have hi : (0:ℝ) < (f i).d := Nat.cast_pos.mpr (h i).1
  have hj : (0:ℝ) < (f j).d := Nat.cast_pos.mpr (h j).1
  lt_of_mul_lt_mul_left
    (show (f i).d * ((f j).d:ℝ) * x j < (f i).d * ((f j).d:ℝ) * x i by
      linarith only [hz, mul_le_mul_of_nonneg_right (Sides.bounds (h j) (hu j) (hv j)).2 hi.le,
        mul_le_mul_of_nonneg_right (Sides.bounds (h i) (hu i) (hv i)).1 hj.le]) (mul_pos hi hj).le

def Sorted (s : Bool) (x : ℕ → ℝ) := x 0 ≤ x 1 ∧ (s = true → x 1 ≤ x 2)
def OrderedSafe (s : Bool) (f : Cell) (P : Params) (X Y : ℕ) : Prop :=
  ∀ x u v, Sorted s x → Inside f x u v → (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
    Bad P X u v true → Bad P Y u v false → False

theorem full {s f P X Y} (h : Safe P X Y) : OrderedSafe s f P X Y :=
  fun _ _ _ _ _ hu hv hX hY => h _ _ hu hv hX hY

theorem skip01 {s} {f : Cell} {P X Y} (h : Separated (f 0) (f 1)) : OrderedSafe s f P X Y :=
  fun _ _ _ ho hi hu hv _ _ => ho.1.not_gt (separated hi hu hv h)

theorem skip12 {f : Cell} {P X Y} (h : Separated (f 1) (f 2)) : OrderedSafe true f P X Y :=
  fun _ _ _ ho hi hu hv _ _ => (ho.2 rfl).not_gt (separated hi hu hv h)

theorem ordered_split (P : Params) (hp : Pre P) (a : ℕ) {s f X Y}
    (hl : OrderedSafe s (next f a 0) P (child P a 0 X) (child P a 0 Y))
    (hr : OrderedSafe s (next f a 1) P (child P a 1 X) (child P a 1 Y)) :
    OrderedSafe s f P X Y :=
  fun _ u v ho hi hu hv hx hy =>
    have hx' := descend P hp a _ hu hv hx
    have hy' := descend P hp a _ hu hv hy
    if he : u (min a 2) ≤ v (min a 2) then
      have l := (if_pos he).mp hx'
      hl _ _ _ ho (hi.up a) hu l.1 l.2 ((if_pos he).mp hy').2
    else
      have r := (if_neg he).mp hx'
      hr _ _ _ ho (hi.down a) r.1 r.2.1 r.2.2 ((if_neg he).mp hy').2.2

end T22.ForceBern
