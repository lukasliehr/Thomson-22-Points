import T22.SplitStarTry

/-! Check at most six candidate edges per named degree-four marker.
At saturation the two markers are ordered, so only the smaller one
has to process the common edge. -/
noncomputable section
namespace T22.Split.Stars
open Layers CAP CAP.Enum Finset T22.Rank.Labels

def labels (f : ℕ → Vertex) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 fun j m => Nat.lor m (bitAt (f j).val)

def marked (m : ℕ) : Finset Vertex := univ.filter fun j => m.testBit j.val = true

theorem labels_ok (f : ℕ → Vertex) (len : ℕ) (i : Vertex) :
    (labels f len).testBit i.val = true ↔ ∃ j < len, f j = i := by
  induction len with
  | zero => simp [labels]
  | succ k ih =>
    change ((labels f k ||| bitAt (f k).val).testBit i.val = true) ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,at_bit,decide_eq_true_eq,Fin.val_inj]
    exact ⟨fun e => e.elim (fun ⟨j,hj,r⟩ => ⟨j,by omega,r⟩) (fun r => ⟨k,by omega,r⟩),
      fun ⟨j,hj,r⟩ => if h : j = k then .inr (h ▸ r) else .inl ⟨j,by omega,r⟩⟩

theorem marked_mem {m : ℕ} {i : Vertex} :
    i ∈ marked m ↔ m.testBit i.val = true := by simp [marked]

theorem pop_marked (m : ℕ) : population m = (marked m).card :=
  have h (j : Vertex) : (m.testBit j.val).toNat =
      if m.testBit j.val = true then 1 else (0:ℕ) :=
    by cases m.testBit j.val <;> rfl
  (pop22 m).trans ((sum_congr rfl fun j _ => h j).trans
    (by rw [sum_boole,Nat.cast_id];rfl))

def center (u : ℕ) := vertex (val u 0)
def neighbor (u k : ℕ) := vertex (val u (Nat.succ k))
def block (x k : ℕ) := slot 217 x k
def cutWord (u s t : ℕ) :=
  slot 32 (Nat.shiftRight u 25) (Nat.add (Nat.div (Nat.mul t (Nat.sub t 1)) 2) s)

def eligible (q m : ℕ) (sat : Bool) (a i j : Vertex) :=
  testEdge (parent q) i j && (!sat ||
    Nat.ble (bitAt (Nat.succ a.val)) (Nat.land m (Nat.land (parent q i) (parent q j))))

variable {n q u m p : ℕ} {a b i j : Vertex} {dst : Flat} {sat : Bool}

theorem parent_adj (hq : layout q = true) (i j : Vertex) :
    (parent q i).testBit j.val = edge q i j :=
  (congrFun (congrFun (parent_eq hq) i) j)

theorem eligible_ok (hq : layout q = true)
    (hsat : sat = true → 26 ≤ (marked m).card+n)
    (first : First (marked m) n a b) (e : edge q i j = true)
    (ib : edge q i b = true) (jb : edge q j b = true) :
    eligible q m sat a i j = true := by
  refine Bool.and_eq_true_iff.mpr ⟨(bit_iff _ _).trans ((parent_adj hq _ _).trans e),?_⟩
  by_cases h : sat = true
  · apply Bool.or_eq_true_iff.mpr
    right
    apply Nat.ble_eq.mpr
    have bm := first.2.2 (hsat h)
    have ab := first.2.1 bm
    let z := Nat.land m (Nat.land (parent q i) (parent q j))
    have bit : z.testBit b.val = true := by
      simp only [z,Nat.land_eq,Nat.testBit_and,marked_mem.mp bm,parent_adj hq,ib,jb]
      rfl
    have p : 2^b.val ≤ z :=
      le_of_not_gt fun lt => Bool.false_ne_true ((Nat.testBit_lt_two_pow lt).symm.trans bit)
    change 1 <<< (a.val+1) ≤ z
    rw [Nat.one_shiftLeft]
    exact (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ab).trans p
  · simp [Bool.eq_false_iff.mpr h]

def perEdge (dst : Flat) (q n m p u : ℕ) (sat : Bool) (s t : ℕ) :=
  let a := center u
  let i := neighbor u s
  let j := neighbor u t
  !eligible q m sat a i j ||
    use (cutWord u s t) fun w => attempt dst q n a i j w p

def tasks (dst : Flat) (q n m p : ℕ) (sat : Bool) (u : ℕ) :=
  let r := parent q (center u)
  Nat.beq (population r) 4 && included r (labels (neighbor u) 4) &&
  allBelow (fun t => allBelow (fun s => perEdge dst q n m p u sat s t) t) 4

theorem tasks_four (hq : layout q = true)
    (h : tasks dst q n m p sat u = true) : (hood (edge q) (center u)).card = 4 := by
  have t := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  rw [← parent_eq hq,← pop_degree]
  exact t

theorem tasks_ok (hq : layout q = true) (hn : n < 22) (free : Vacant q n)
    (hsat : sat = true → 26 ≤ (marked m).card+n)
    (h : tasks dst q n m p sat u = true)
    (first : First (marked m) n (center u) b)
    (ij : edge q i j = true) (corn : Corners (edge q) i j (center u) b)
    (best : Best (Layers.star (edge q) n i j) i (vertex n))
    (cap : Budget (Layers.star (edge q) n i j) (n+1)) :
    ∃ t, Same (Layers.star (edge q) n i j) (edge t) ∧ t ∈ dst.list := by
  have inc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have find (k : Vertex) (e : edge q k (center u) = true) :
      ∃ r < 4, neighbor u r = k :=
    (labels_ok _ _ k).mp (incl inc _ ((parent_adj hq _ _).trans ((edge_sym q _ _).trans e)))
  obtain ⟨s,hs,rfl⟩ := find i corn.2.1
  obtain ⟨t,ht,rfl⟩ := find j corn.2.2.1
  have step (x y : ℕ) (xy : x < y) (hy : y < 4)
      (ok : eligible q m sat (center u) (neighbor u x) (neighbor u y) = true) :
      attempt dst q n (center u) (neighbor u x) (neighbor u y) (cutWord u x y) p = true := by
    have e := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp (Bool.and_eq_true_iff.mp h).2 y hy) x xy
    simpa only [perEdge,ok,use_eq,Bool.not_true,Bool.false_or] using e
  rcases lt_trichotomy s t with l|eq|r
  · exact attempt_ok hq free hn (step s t l ht (eligible_ok hq hsat first ij corn.2.2.2.1 corn.2.2.2.2))
      (Or.inl best) cap
  · rw [eq] at ij
    simp [edge] at ij
  · rw [swapped] at best cap ⊢
    exact attempt_ok hq free hn (step t s r hs (eligible_ok hq hsat first
      ((edge_sym q _ _).trans ij) corn.2.2.2.2 corn.2.2.2.1)) (Or.inr best) cap

end T22.Split.Stars
#print axioms T22.Split.Stars.tasks_ok
