import T22.PriceLedger
import T22.LocalStrongGram

/-! The factor records store 36 × 22 entries in 16-bit slots. Each
outer product uses the same packed Gram operation as the all-contact
branch. All prices and vertices are addressed with the supplied labelling. -/
noncomputable section
namespace T22.Price.Replay
open Finset Rank Rank.Labels CAP CAP.Enum
open T22.Packed.Fast (biasedGram gram_cast diag diag_cast)

structure Payload where
  factors : ℕ
  arcs : ℕ
  losses : ℕ
  A : ℕ
  B : ℕ
  C : ℕ
  pairs : ℕ
  stars : ℕ

def start : Fin 7 → ℕ := ![0,12,17,22,25,28,32]
def ranks : Fin 7 → ℕ := ![12,5,5,3,3,4,4]

theorem ranks_ok : ∀ k, ranks k ≤ 22 := by decide +kernel

def factor (n : ℕ) : Factors 7 where
  rank := ranks
  row k l i := (slot 16 n ((start k + l.val)*22+i.val):ℤ) - 32768

def ij (i j : Label) : ℕ := Nat.add (Nat.mul 22 i.val) j.val

def record (p : Payload) : Record :=
  ⟨factor p.factors,
   fun i j => (slot 28 p.arcs (ij i j):ℤ) - 2^27,
   fun i j => (slot 28 p.losses (ij i j):ℤ) - 2^27,
   p.A,p.B,p.C,
   fun i j => (slot 64 p.pairs (ij i j):ℤ) - 2^63,
   fun i => (slot 40 p.stars i.val :ℤ) - 2^39⟩

def matrix (p : Payload) (k : Fin 7) := biasedGram p.factors (start k) (ranks k)

def get (m : Fin 7 → ℕ) (i j : Label) (k : Fin 7) :=
  (slot 40 (m k) (i.val+23*j.val) : ℤ) - 34359738368

theorem get_eq (p : Payload) (i j : Label) :
    get (matrix p) i j = fun k => gram (record p).F k i j :=
  funext fun k =>
    (sub_eq_iff_eq_add').mpr (gram_cast (n := p.factors) (s := start k) (ranks_ok k) i j)

def diagonal (m : Fin 7 → ℕ) :=
  (Lanes.add (fun k => diag (m k)):ℤ) - 7 * 22 * 34359738368

theorem diagonal_eq (p : Payload) :
    diagonal (matrix p) = traceZ (record p).F :=
  have e (k : Fin 7) : (diag (matrix p k):ℤ) =
      22 * 34359738368 + ∑ i, gram (record p).F k i i :=
    by simpa only [sq] using! diag_cast (n := p.factors) (s := start k) (ranks_ok k)
  by
    simp only [diagonal, Lanes.add_spec, e, sum_add_distrib, sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,traceZ]
    rw [sum_comm,← mul_assoc,add_comm,add_sub_cancel_right]

def amount (p : Payload) (m : Fin 7 → ℕ) :=
  let w := record p
  Rank.total (fun i => Rank.total (fun j => if i<j then w.minPair i j else 0)) +
    2^26 * (Rank.total w.minStar - 5*w.A + 2*w.B - 12*w.C - diagonal m)

theorem amount_eq (p : Payload) : amount p (matrix p) = (record p).total := by
  simp only [amount, Rank.total_eq, diagonal_eq, Record.total, Rank.pairs]

end T22.Price.Replay
