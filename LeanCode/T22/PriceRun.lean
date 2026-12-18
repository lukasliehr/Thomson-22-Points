import T22.PriceQuick

/-! Pair enumeration from the graph6 common-neighbor gather. The
positive and negative offsets stay separate up to the packed test. -/
noncomputable section
namespace T22.Price.Quick
open CAP CAP.Enum Rank Rank.Labels Replay

def credit (z : TypeKey) : ℕ :=
  Nat.add 18446744073709551616 (Nat.mul 9007199254740992
    (Nat.add z.gone (if z.weak then 2 else 0)))

def debit (p : Payload) (i j : Label) (z : TypeKey) : ℕ :=
  Nat.add (slot 64 p.pairs (ij i j))
    (Nat.mul 67108864 (Nat.add (Nat.mul z.gone (slot 28 p.losses (ij i j)))
      (if z.weak then Nat.add (slot 28 p.arcs (ij i j)) (slot 28 p.arcs (ij j i)) else 0)))

theorem net_eq (p : Payload) (i j : Label) (z : TypeKey) :
    (credit z : ℤ) - debit p i j z = 2^63 - (record p).cost i j z :=
  by cases h : z.weak <;> simp only [credit,debit,Record.cost,record,Nat.add_eq,Nat.mul_eq,
    h,Bool.false_eq_true,if_true,if_false,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero] <;> ring

def row (p : Payload) (M : Weights) (i j : Label) (z : TypeKey) : Bool :=
  accepts (fun k => slot 40 (M k) (i.val+23*j.val))
    (Lanes.shared z.index) (credit z) (debit p i j z)

theorem row_ok {p : Payload} {M : Weights} {i j : Label} {z : TypeKey}
    (h : row p M i j z = true) : lane p M i j z = true :=
  accepts_ok (z := fun k => slot 40 (M k) (i.val+23*j.val)) (net_eq p i j z) h

def neighbors (q : ℕ) (i : Label) := Direct.Wide.neigh q i

def pair (q : ℕ) (p : Payload) (M : Weights) (i j : Label) : Bool :=
  let f := row p M i j
  if edge q i j then
    allBelow (fun h => f ⟨true,2,h,false⟩) 3 &&
    (Nat.beq (Direct.Fast.count (neighbors q i)) 4 || Nat.beq (Direct.Fast.count (neighbors q j)) 4 ||
      f ⟨true,2,0,true⟩)
  else
    let c := Direct.Fast.count (Nat.land (neighbors q i) (neighbors q j))
    allBelow (fun h => f ⟨false,c,h,false⟩) (c+1)

theorem pair_ok {q : ℕ} {p : Payload} {M : Weights} {i j : Label}
    (hg : q < 2^234) (h : pair q p M i j = true) : testPair q p M i j = true := by
  simp only [pair,neighbors,Direct.Wide.neigh_eq hg i,Direct.Wide.neigh_eq hg j,
    Direct.Fast.common_eq',Direct.Fast.deg_eq] at h
  by_cases e : edge q i j = true
  · rw [if_pos e] at h
    rw [testPair,if_pos e]
    exact
      let ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      Bool.and_eq_true_iff.mpr ⟨(allBelow_iff _ _).mpr (fun _ ht =>
        row_ok ((allBelow_iff _ _).mp a _ ht)), (Bool.or_eq_true _ _).mpr
          (((Bool.or_eq_true _ _).mp b).imp id row_ok)⟩
  · rw [if_neg e] at h
    rw [testPair,if_neg e]
    exact (allBelow_iff _ _).mpr fun _ ht => row_ok ((allBelow_iff _ _).mp h _ ht)


def allOK (q : ℕ) (p : Payload) :=
  allPairs fun i j => !(Nat.blt i.val j.val) || pair q p (matrix p) i j

def all (q : ℕ) (p : Payload) (w : ℕ) :=
  Nat.blt q (Nat.shiftLeft 1 234) && checkTotal p && Stripe.stars q p w && allOK q p

theorem check {q w : ℕ} {p : Payload} (h : all q p w = true) :
    ∃ r, Valid q r :=
  let ⟨t,a⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,s⟩ := Bool.and_eq_true_iff.mp t
  let ⟨g,z⟩ := Bool.and_eq_true_iff.mp c
  have hg : q < 2^234 := (Nat.blt_eq.mp g).trans_eq (Nat.one_shiftLeft _)
  have step (i j : Label) :
      ((!Nat.blt i.val j.val) || testPair q p (matrix p) i j) = true :=
    (Bool.or_eq_true _ _).mpr (((Bool.or_eq_true _ _).mp
      (allPairs_sound a i j)).imp id (pair_ok hg))
  Stripe.supply s z ((allBelow_iff _ 22).mpr fun i _ =>
    (allBelow_iff _ 22).mpr fun j _ => step (vertex i) (vertex j))

end T22.Price.Quick
