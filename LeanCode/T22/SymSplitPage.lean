import T22.SymSplitLookup

/-! First compare the two endpoint degrees. The remaining pair
enters the priority only when both endpoint keys agree. -/
noncomputable section
namespace T22.Split.Sym
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (shorter)
def priority2 (i j : Nat) :=
  Bool.rec (motive := fun _ => Nat)
    (Nat.add (Nat.mul 32 j) i) (Nat.add (Nat.mul 32 i) j) (Nat.blt i j)

def boundAt (m : Table) (x y : Vertex) :=
  priority2 (population (m x)) (population (m y))

def less (m : Table) (x y c d i k a b : Vertex) :=
  frcN (boundAt m x y) fun u => frcN (boundAt m i k) fun v =>
    Nat.blt u v || (Nat.beq u v && Nat.blt (boundAt m c d) (boundAt m a b))

def probe (m : Table) (i z a b x y c d w : Vertex) :=
  corners m i z a b && corners m x y c d && noSquare m x y c d w &&
    less m x y c d i z a b

def probeFive (m : Table) (i k a b x y c d w z : Vertex) :=
  corners m i k a b && corners m x y c d && Five.clear m x y c d w z &&
    less m x y c d i k a b

def first (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :=
  probe (activeRows q n i R s r) i (vertex n) (R.order.fn (vertex s))
    (R.order.fn (vertex r)) (vertex (val w 0)) (vertex (val w 1))
    (vertex (val w 2)) (vertex (val w 3)) (vertex (val w 4))

def second (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :=
  probeFive (activeRows q n i R s r) i (vertex n) (R.order.fn (vertex s))
    (R.order.fn (vertex r)) (vertex (val w 0)) (vertex (val w 1))
    (vertex (val w 2)) (vertex (val w 3)) (vertex (val w 4)) (vertex (val w 5))

def routeCheck (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :=
  if Nat.blt w 33554432 then first q n i R s r w
  else frcN (payload R (Nat.sub w 33554432)) (lookup b q n i R s r)

def gate (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :=
  frcN (tag R s r) fun w =>
  if Nat.beq (Nat.shiftRight w 5) 1048575 then
      Gate.over (activeRows q n i R s r) (Nat.land w 31)
  else routeCheck b q n i R s r w

def admit (count : Nat) (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :=
  !sourceGate count n (parent q) R s r || gate b q n i R s r

def extra (count : Nat) (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) (s r : Nat) :=
  if Nat.beq (Five.key R s r) 500 then
    frcN (payload R (Five.pointer R s r)) (second q n i R s r)
  else admit count b q n i R s r

def sweep (more : Bool) (count : Nat) (b : Flat) (q n : Nat) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then familyHint q i R.order.fwd
  else shorter q n i R && scan (if more then extra count b q n i R else admit count b q n i R) R

def link (more : Bool) (count : Nat) (b : Flat) (q n : Nat) (i : Vertex) (z : Nat) :=
  frcN (Nat.land 31 z) fun d =>
  frcN (Nat.shiftRight z 5) fun w =>
  let jump := Nat.add 110 (Nat.mul 26 (Nat.div (Nat.mul (Nat.sub d 1) (Nat.sub d 2)) 2))
  frcN (if Nat.beq d 0 then w else Nat.shiftRight w jump) fun f =>
    sweep more count b q n i ⟨d,⟨f,w⟩,[]⟩

def track (more : Bool) (b : Flat) (n q z : Nat) :=
  frcN q fun g =>
  if Nat.blt z 22 then Gate.over (parent g) z
  else frcN (fourCount (parent g)) fun count =>
    Nat.blt 26 (Nat.add count n) ||
    allBelow (fun j => frcN (Nat.shiftRight z (slot 16 z j)) fun u =>
      link more count b g n (vertex j) u) n

def test (more : Bool) (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => track more b n (a.row j) z && test more a b n (Nat.succ j) h l

theorem popBound (x : Nat) : population x ≤ 28 := by
  have small (v : ℕ) : pop6 v ≤ 7 := Nat.and_le_left
  unfold population
  simp only [Nat.add_eq]
  exact Nat.add_le_add (small _) (Nat.add_le_add (small _) (Nat.add_le_add (small _) (small _)))

theorem priority2_eq (x y : ℕ) : priority2 x y = min x y * 32 + max x y := by
  unfold priority2
  by_cases h : x < y
  · rw [Nat.blt_eq.mpr h,min_eq_left h.le,max_eq_right h.le]
    exact congrArg (· + y) (Nat.mul_comm 32 x)
  · have e := Nat.le_of_not_gt h
    rw [Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp h),min_eq_right e,max_eq_left e]
    exact congrArg (· + x) (Nat.mul_comm 32 y)

theorem key_bound (m : Table) (x y : Vertex) : boundAt m x y < 1024 := by
  rw [boundAt,priority2_eq]
  have e := popBound (m x)
  have f := popBound (m y)
  omega

theorem rank_eq (m : Table) (x y a b : Vertex) :
    cost m x y a b = 1024 * boundAt m x y + boundAt m a b := by
  simp only [cost,priority,boundAt,priority2_eq]
  ring

theorem less_eq (m : Table) (x y c d i k a b : Vertex) :
    less m x y c d i k a b = Nat.blt (cost m x y c d) (cost m i k a b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [less,forced,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,rank_eq]
  have h := key_bound m c d
  have u := key_bound m a b
  omega

theorem first_eq (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :
    first q n i R s r w = Layers.detect q n i R s r w :=
  by simp only [first,Layers.detect,probe,Layers.probe,less_eq]

theorem second_eq (q n : Nat) (i : Vertex) (R : Ring) (s r w : Nat) :
    second q n i R s r w = Five.detect q n i R s r w :=
  by simp only [second,Five.detect,probeFive,Five.probe,less_eq]

variable (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) (s r : ℕ)

theorem route_eq (v : ℕ) :
    frcN v (lookup b q n i R s r) = use v (Layers.lookup b q n i R s r) :=
  (forced _ _).trans ((lookup_eq b q n i R s r v).trans (use_eq _ _).symm)

theorem branch_eq :
    routeCheck b q n i R s r (tag R s r) = Flat.branch b q n i R s r := by
  rw [routeCheck,Flat.branch,use_eq]
  apply congrArg₂ (ite (Nat.blt (tag R s r) 33554432 = true))
  · exact first_eq _ _ _ _ _ _ _
  · exact route_eq _ _ _ _ _ _ _ _

theorem gate_eq :
    gate b q n i R s r = Gate.admit b q n i R s r := by
  rw [gate,Gate.admit,forced,use_eq,branch_eq]

theorem admit_eq (c : ℕ) :
    admit c b q n i R = Orbits.admit c b q n i R :=
  funext fun s => funext fun r => congrArg (!sourceGate c n (parent q) R s r || ·)
    (gate_eq b q n i R s r)

theorem extra_eq (c : ℕ) :
    extra c b q n i R = Five.admit c b q n i R := by
  funext s r
  simp only [extra,Five.admit,forced,use_eq,second_eq,admit_eq]

theorem sweep_eq (c : ℕ) (more : Bool) :
    sweep more c b q n i R =
    if more then Five.sweep c b q n i R else ShortOrbit.sweep c b q n i R := by
  cases more <;> simp only [sweep,Five.sweep,ShortOrbit.sweep,admit_eq,extra_eq,if_true,
    Bool.false_eq_true,if_false]

theorem link_eq (c : ℕ) (u : ℕ) (more : Bool) :
    link more c b q n i u = sweep more c b q n i (packetRing u) := by
  simp only [link,forced,packetRing]

theorem track_true (z : ℕ) : track true b n q z = Five.track b n q z := by
  simp only [track,forced,Five.track,use_eq,link_eq,sweep_eq,if_true]

theorem track_false (z : ℕ) : track false b n q z = ShortOrbit.track b n q z := by
  simp only [track,forced,ShortOrbit.track,use_eq,link_eq,sweep_eq,Bool.false_eq_true,if_false]

theorem test_true (a b : Flat) (n lo hi : ℕ) (xs : List ℕ) :
    test true a b n lo hi xs = Five.test a b n lo hi xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons t l ih => rw [test,Five.test,track_true,ih]

theorem test_false (a b : Flat) (n lo hi : ℕ) (xs : List ℕ) :
    test false a b n lo hi xs = ShortOrbit.test a b n lo hi xs := by
  induction xs generalizing lo with
  | nil => rfl
  | cons t l ih => rw [test,ShortOrbit.test,track_false,ih]

theorem five {a b : Flat} {n lo hi : ℕ} {xs : List ℕ} (hn : n < 22)
    (h : test true a b n lo hi xs = true) : Orbits.Slice a b n lo hi :=
  Five.check (xs := xs) hn ((test_true a b n lo hi xs).symm.trans h)

theorem orbits {a b : Flat} {n lo hi : ℕ} {xs : List ℕ} (hn : n < 22)
    (h : test false a b n lo hi xs = true) : Orbits.Slice a b n lo hi :=
  ShortOrbit.check (xs := xs) hn ((test_false a b n lo hi xs).symm.trans h)

end T22.Split.Sym
