import T22.DirectGram
import CAP.PSD.GramSound
import T22.RankLabels

/-!
# Small integer rank witnesses
The 21 columns are a positive pair followed by 19 subtracted Gram
columns. Entries use 2^-12 units, so all resulting slopes are already
on the 2^-24 grid of the shared curves.
-/
noncomputable section
namespace T22.Rank.Direct
open CAP CAP.PSD Labels

namespace Fast
open Finset
def mag (x y : ℕ) := Nat.add (Nat.sub x y) (Nat.sub y x)

theorem mag_cast (x y : ℕ) : (mag x y : ℤ) = |(x : ℤ) - y| := by
  simp only [mag,Nat.add_eq,Nat.sub_eq]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

def addUp (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => Nat.add s (f i))

theorem addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ i : Fin n, f i :=
  Nat.rec (motive := fun n => addUp f n = ∑ i : Fin n, f i)
    (by simp [addUp])
    (fun k ih => by rw [Fin.sum_univ_castSucc]; exact congrArg (· + f k) ih) n

end Fast
open Fast

namespace Bin
def biasZ : ℕ := 2^31
end Bin

structure Ticket where
  graph : ℕ
  factor : ℕ
  hint : ℕ

def w : ℕ := 36
def c : ℕ := 8192
def u (x : ℕ) (i : ℕ) := slot 756 x i

def valid (x : ℕ) := CAP.Enum.allBelow (fun i => colOk w 21 14 (u x i)) 22

def flip (y : ℕ) :=
  let lo := Nat.land y (mask 72)
  let hi := Nat.sub (Nat.mul 16384 (ones w 19)) (Nat.shiftRight y 72)
  Nat.add lo (Nat.shiftLeft hi 72)

def code (n x y : ℕ) :=
  let d := dotP w n x (revP w y n)
  let a := dotP w n x (ones w n)
  let b := dotP w n y (ones w n)
  Nat.sub (Nat.add d (Nat.add Bin.biasZ (Nat.mul n (Nat.mul c c)))) (Nat.mul c (Nat.add a b))

def value (x i j : ℕ) := code 21 (u x i) (flip (u x j))

def colWord (x k : ℕ) :=
  addUp (fun i => Nat.shiftLeft (slot w (u x i) k) (Nat.mul w i)) 22

def first (x k : ℕ) := Nat.sub (code 22 (colWord x k) (colWord x k)) Bin.biasZ
def cross (x : ℕ) := mag (code 22 (colWord x 0) (colWord x 1)) Bin.biasZ

end T22.Rank.Direct
