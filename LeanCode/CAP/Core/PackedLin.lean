module

public import CAP.Core.Packed
public import CAP.Core.Force

/-!
# E1 for polynomials in two variables with sparse factors (`Init` only)

**Statement.** Let `s`, `u` be elements of a commutative ring. For finitely many pairs of a sparse polynomial `T_a`
with integer coefficients and a polynomial `N_a` with integer coefficients, both in `s` and `u`,

  `∑ a, T_a(s, u) * N_a(s, u) = 0`.

**Data.** A polynomial in two variables is laid out in rows of `S` slots: the coefficient of `s ^ p * u ^ j` stands
at the position `p * S + j`. `N_a` is a pair `(P, M)` of packed numbers with slots of the width `W`, for the
positive and the negative parts of its coefficients, with `np` rows; only the first `Sa` slots of a row are used,
and every slot is below `2 ^ k`. `T_a` is a list of terms `(t, cp, cn)`: the coefficient `cp - cn` at the position
`t`. An item is the tuple `(T_a, P, M, np, Sa, k)`.

**The test.** The identity at the point `s = 2 ^ (W * S)`, `u = 2 ^ W`, which is one identity of integers: a
product of polynomials is a product of numbers, and a product with a sparse polynomial is a sum of shifts. Three
conditions make the identity of numbers an identity of polynomials. The slots are below `2 ^ k` and the unused
slots of a row vanish: two bitwise conjunctions with masks (`slotsOk`, for the slots and for the rows). No shift
moves a used slot out of its row: `t % S + Sa ≤ S` (`termsOk`). The coefficients of the sum are below `2 ^ W` in
absolute value: `∑ a, |T_a|₁ * 2 ^ k < 2 ^ W` (`linBound`). Then the digits of zero in the base `2 ^ W` are the
coefficients, and all of them vanish.

An integer is a pair `(p, n)` of natural numbers for `p - n`. A product first brings both factors into the form
with one part equal to zero, so that it costs one product of long numbers (`zmulK`).

The functions are bit-exact with `certgen/packlin.py`, which was written first.
-/

@[expose] public section

namespace CAP

/-- The value of a sparse polynomial at `2 ^ W`: the sums of `cp * 2 ^ (W * t)` and of `cn * 2 ^ (W * t)`. -/
noncomputable def spNum (W : Nat) : List (Nat × Nat × Nat) → Nat × Nat :=
  List.rec (motive := fun _ => Nat × Nat) (0, 0)
    (fun x _ ih => (Nat.add ih.1 (Nat.shiftLeft x.2.1 (Nat.mul W x.1)),
      Nat.add ih.2 (Nat.shiftLeft x.2.2 (Nat.mul W x.1))))

/-- The sum of `cp + cn` over the terms. -/
noncomputable def spL1 : List (Nat × Nat × Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun x _ ih => Nat.add (Nat.add x.2.1 x.2.2) ih)

/-- The number `c` has `n` slots of the width `w`, all below `2 ^ k`. -/
def slotsOk (w n k c : Nat) : Bool :=
  Nat.blt c (Nat.shiftLeft 1 (Nat.mul w n)) &&
    Nat.beq (Nat.land c (Nat.mul (Nat.sub (Nat.shiftLeft 1 w) (Nat.shiftLeft 1 k)) (ones w n))) 0

/-- Every shift keeps a polynomial with `na` slots, of which a row uses `Sa`, inside `n` slots and inside its
rows. -/
noncomputable def termsOk (S na Sa n : Nat) : List (Nat × Nat × Nat) → Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x _ ih => Nat.ble (Nat.add x.1 na) n && Nat.ble (Nat.add (Nat.mod x.1 S) Sa) S && ih)

/-- The conditions on an item `(T, P, M, np, Sa, k)`. -/
noncomputable def itemOk (W S n : Nat) (it : List (Nat × Nat × Nat) × Nat × Nat × Nat × Nat × Nat) : Bool :=
  slotsOk W (Nat.mul it.2.2.2.1 S) it.2.2.2.2.2 it.2.1 && slotsOk W (Nat.mul it.2.2.2.1 S) it.2.2.2.2.2 it.2.2.1 &&
    slotsOk (Nat.mul W S) it.2.2.2.1 (Nat.mul W it.2.2.2.2.1) it.2.1 &&
    slotsOk (Nat.mul W S) it.2.2.2.1 (Nat.mul W it.2.2.2.2.1) it.2.2.1 &&
    Nat.ble it.2.2.2.2.1 S && termsOk S (Nat.mul it.2.2.2.1 S) it.2.2.2.2.1 n it.1

noncomputable def itemsOk (W S n : Nat) : List (List (Nat × Nat × Nat) × Nat × Nat × Nat × Nat × Nat) → Bool :=
  List.rec (motive := fun _ => Bool) true (fun it _ ih => itemOk W S n it && ih)

/-- `∑ a, |T_a|₁ * 2 ^ k`. -/
noncomputable def linBound : List (List (Nat × Nat × Nat) × Nat × Nat × Nat × Nat × Nat) → Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun it _ ih => Nat.add (Nat.shiftLeft (spL1 it.1) it.2.2.2.2.2) ih)

/-- The function `k` at the product of the integers `a.1 - a.2` and `P - M`, as a pair of numerals. -/
noncomputable def zmulK {α : Type} (a : Nat × Nat) (P M : Nat) (k : Nat → Nat → α) : α :=
  frcN a.1 (fun yp => frcN a.2 (fun ym => frcN (Nat.sub yp ym) (fun y1 => frcN (Nat.sub ym yp) (fun y2 =>
    frcN (Nat.sub P M) (fun d1 => frcN (Nat.sub M P) (fun d2 =>
      frcN (Nat.add (Nat.mul y1 d1) (Nat.mul y2 d2)) (fun q =>
        frcN (Nat.add (Nat.mul y1 d2) (Nat.mul y2 d1)) (fun m => k q m))))))))

/-- The integer `p - n + ∑ a, T_a N_a` at the point of the test is zero. -/
noncomputable def linGo (W : Nat) :
    List (List (Nat × Nat × Nat) × Nat × Nat × Nat × Nat × Nat) → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Bool) (fun p n => Nat.beq p n)
    (fun it _ ih p n => zmulK (spNum W it.1) it.2.1 it.2.2.1
      (fun q m => frcN (Nat.add p q) (fun p' => frcN (Nat.add n m) (fun n' => ih p' n'))))

/-- **The test.** -/
noncomputable def linB (W S n : Nat) (items : List (List (Nat × Nat × Nat) × Nat × Nat × Nat × Nat × Nat)) :
    Bool :=
  Nat.ble 1 W && Nat.ble 1 S && itemsOk W S n items && Nat.blt (linBound items) (Nat.shiftLeft 1 W) &&
    linGo W items 0 0

/-- The sum of the slots of `N`, if it is below `2 ^ W - 1`. -/
def digSum (W N : Nat) : Nat := Nat.mod N (mask W)

/-- The concatenation of two lists. -/
noncomputable def appL {α : Type} (a b : List α) : List α :=
  List.rec (motive := fun _ => List α) b (fun x _ ih => x :: ih) a

/-- The concatenation of the lists `f k m` for the entries `m` of a list and their indices `k`, from `k₀` on. -/
noncomputable def termsFrom {α : Type} (f : Nat → Nat → List α) : List Nat → Nat → List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun m _ ih k => appL (f k m) (ih (Nat.succ k)))

end CAP
