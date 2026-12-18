import T22.ChartSideData

/-! Six separated products per cell. Each lane of the packed residual
is biased at 2^60 + 2^26. Matching the upper 37 bits then puts the
unbiased residual in [-2^26,2^26). -/
noncomputable section
namespace T22.Price.Chart.Fit.Side
open CAP

def gather (s : ℕ) (a : Vect) :=
  Nat.add (a 0) (Nat.shiftLeft
    (Nat.add (a 1) (Nat.shiftLeft
      (Nat.add (a 2) (Nat.shiftLeft
        (Nat.add (a 3) (Nat.shiftLeft
          (Nat.add (a 4) (Nat.shiftLeft (a 5) s)) s)) s)) s)) s)

structure Plane where
  f : Vect
  g : Vect
  h : Vect

def Plane.word (p : Plane) : ℕ :=
  Nat.mul (Nat.mul (gather 2304 p.f) (gather 384 p.g)) (gather 64 p.h)

def Plane.value (p : Plane) (a b c : Fin 6) := p.f a * p.g b * p.h c

def J := ones 64 216
def bias := 2^60 + 2^26 - 2^28 * M

def high (d : Bool) (p : Plane) (raw : ℕ) :=
  Nat.add (Nat.add (Nat.mul M raw) (Nat.mul bias J)) (if d then p.word else 0)

def low (d : Bool) (p q : Plane) :=
  Nat.add p.word (if d then 0 else q.word)

def test (d : Bool) (p q : Plane) (raw : ℕ) :=
  Nat.beq (Nat.land raw (Nat.mul (2^64-2^32) J)) 0 &&
    Nat.beq (Nat.land (Nat.sub (high d q raw) (low d p q)) (Nat.mul (2^64-2^27) J)) (Nat.mul (2^60) J)

def plain : Vect := fun _ => 1

def trial (w : Bool) (i j k : ℕ) (d : Bool) :=
  let x := line w false i
  let y := line false w j
  let z := line false w k
  let f := coeff w false i d
  let g := coeff false w j d
  let h := coeff false w k d
  (test d ⟨f,plain,z⟩ ⟨f,y,plain⟩ (column w i j k (if d then 4 else 3)) &&
    test d ⟨x,g,plain⟩ ⟨plain,g,z⟩ (column w i j k (if d then 7 else 6))) &&
    test d ⟨plain,y,h⟩ ⟨x,plain,h⟩ (column w i j k (if d then 10 else 9))

def cells (w : Bool) (i : ℕ) :=
  Enum.allBelow (fun j => Enum.allBelow (fun k =>
    trial w i j k false && trial w i j k true) (count false w)) (count false w)

def factor (b : Vect) (d : Bool) (c : Fin 2) :=
  let t := b (if c.val=0 then 0 else 5)
  if d then 2*M - 2*t else 2*M + 2*t

def core (b f : Vect) (d : Bool) (i : Fin 12) :=
  ∑ a : Fin 6, ∑ e : Fin 6, ∑ c : Fin 2,
    if a.val+e.val+c.val = i.val then
      Nat.choose 5 a.val * f a * (Nat.choose 5 e.val * f e) * factor b d c
    else 0

def scalar (b f : Vect) (d : Bool) :=
  (∀ a, b a ≤ M) ∧ (∀ a, E ≤ f a ∧ f a < 2^28) ∧
  (∀ i : Fin 12, core b (fun a => f a - E) d i ≤ Nat.choose 11 i.val * U^2 * M) ∧
  (∀ i : Fin 12, Nat.choose 11 i.val * U^2 * M ≤ core b (fun a => f a + E) d i)

instance (b f : Vect) (d : Bool) : Decidable (scalar b f d) := by
  unfold scalar
  infer_instance

end T22.Price.Chart.Fit.Side
