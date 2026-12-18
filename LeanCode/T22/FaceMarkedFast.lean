import T22.FaceMarkedScan
import T22.RankMarkedQuiet

/-! Fixed-denominator evaluation of univariate monomials. The numerator
and the coefficient bound are accumulated separately, with the known
power of the denominator, avoiding repeated greatest common divisors. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Swift

def numer (x : Entry) (f : ℕ → ℤ) :=
  Nat.rec (motive := fun _ => ℤ) (f 0) fun i y =>
    Int.add (Int.mul x.den y) (Int.mul (f i.succ) (x.num^i.succ))

def size (x : Entry) (f : ℕ → ℤ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0).natAbs fun i y =>
    Nat.add (Nat.mul x.den y) (Nat.mul (f i.succ).natAbs (Nat.pow x.bound i.succ))

def sum (x : Entry) (f : ℕ → ℤ) (d n : ℕ) : Entry :=
  ⟨Nat.mul d (Nat.pow x.den n),Nat.mul x.deg n,size x f n,numer x f n⟩

theorem eq (x : Entry) (f : ℕ → ℤ) {d : ℕ} (hd : 0 < d) (hx : 0 < x.den) :
    ∀ n, sum x f d n = total (fun i => (rat (f i) d).times (x.power i)) (n+1)
  | 0 => by
    change sum x f d 0 = (integer 0).plus ((rat (f 0) d).times (x.power 0))
    simp [sum,Entry.plus,Entry.integer,Entry.rat,Entry.times,Entry.power,
      numer,size,Nat.div_self hd]
  | n+1 => by
    let A := d*x.den^n
    let B := d*x.den^(n+1)
    have hB : B = A*x.den := by simp [B,A,pow_succ,mul_assoc]
    have ha : 0 < A := Nat.mul_pos hd (pow_pos hx n)
    have hb : 0 < B := Nat.mul_pos hd (pow_pos hx (n+1))
    have l : Nat.lcm A B = B := Nat.lcm_eq_right (hB ▸ Nat.dvd_mul_right _ _)
    have u : B/A = x.den := by rw [hB,Nat.mul_div_cancel_left _ ha]
    change _ = (total (fun i => (rat (f i) d).times (x.power i)) (n+1)).plus
        ((rat (f (n+1)) d).times (x.power (n+1)))
    rw [←eq x f hd hx n]
    change (⟨B,x.deg*(n+1),x.den*size x f n+(f (n+1)).natAbs*x.bound^(n+1),
        (x.den:ℤ)*numer x f n+f (n+1)*x.num^(n+1)⟩:Entry) =
      (⟨A,x.deg*n,size x f n,numer x f n⟩:Entry).plus
        ⟨B,0+x.deg*(n+1),(f (n+1)).natAbs*x.bound^(n+1),f (n+1)*x.num^(n+1)⟩
    simp only [Entry.plus,l,u,Nat.div_self hb,zero_add,one_mul,Nat.cast_one,
      max_eq_right (Nat.mul_le_mul_left x.deg (Nat.le_succ n))]

open Piece

def vector (f : Factors) (x : Entry) (k : ℕ) :=
  sum x (f.num k) 1 (if k < 20 then 9 else 2)

theorem vector_eq (f : Factors) (x : Entry) (hx : 0 < x.den) (k : ℕ) :
    vector f x k = f.lane k x := by
  unfold vector Factors.lane Factors.width
  split <;> exact eq _ _ (by decide) hx _

def evaluate (f : Factors) (x : Entry) :=
  (rat f.scale (2^96)).times (total (fun k =>
    (Factors.mult k x).times ((vector f x k).power 2)) f.count)

theorem evaluate_eq (f : Factors) (x : Entry) (hx : 0 < x.den) :
    evaluate f x = f.calcAt x := by
  simp only [evaluate,Factors.calcAt,vector_eq f x hx]

end Swift
end T22.Labelled.Seal.Marked
