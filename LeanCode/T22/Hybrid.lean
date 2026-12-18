import T22.DirectStream
import T22.SiteKernel

/-! Ordered first-pass blocks. Each record has one of three meanings.

* Up to 44 bits select vertex shifts in the shared table.
* The following range names an exact entry in the survivor list.
* All other words encode two signed Gram factors and the support indices.

The layout of the last word is merely a hint. The test checks all
digits after expansion, so a malformed word cannot bypass any comparison.
-/
namespace T22.Census.Hybrid
noncomputable section
open CAP Rank.Direct

def space (k x : ℕ) := frcN x fun n =>
  Nat.land (Nat.lor n (Nat.shiftLeft n (Nat.mul 22 k)))
    (Nat.mul (mask (Nat.mul 14 k)) (ones (Nat.mul 36 k) ((461+k)/k)))

def widen (x : ℕ) :=
  space 1 (space 2 (space 4 (space 8 (space 16 (space 32
    (space 64 (space 128 (space 256 x))))))))

def small : ℕ := 17592186044416
def big : ℕ := 35184372088832

def accept (q w : ℕ) : Bool :=
  if Nat.blt w small then Site.passed q w
  else if Nat.blt w big then
    Nat.blt (Nat.sub w small) residual.size && Nat.beq (residual.row (Nat.sub w small)) q
  else frcN (widen (Nat.shiftRight w 2310)) fun x =>
    Row.check ⟨q,x,Nat.land w (mask 2310)⟩

def Covered (q : ℕ) : Prop := residual.has q ∨ (∃ x, Site.passed q x = true) ∨ Priced q

theorem sound {q w : ℕ} (h : accept q w = true) : Covered q :=
  if h₁ : Nat.blt w small = true then Or.inr (.inl ⟨w, by simpa only [accept,if_pos h₁] using h⟩)
  else if h₂ : Nat.blt w big = true then
    have hh : Nat.sub w small < residual.size ∧ residual.row (Nat.sub w small) = q :=
      by simpa only [accept, if_neg (show ¬ w < small from fun t => h₁ (Nat.blt_eq.mpr t)),
        if_pos (Nat.blt_eq.mp h₂), Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] using h
    Or.inl ⟨_, hh⟩
  else Or.inr (.inr ⟨widen (Nat.shiftRight w 2310),Nat.land w (mask 2310),
    by simpa only [accept,if_neg h₁,if_neg h₂,show ∀ (n : ℕ) (f : ℕ → Bool), frcN n f = f n from fun _ _ => rfl] using h⟩)

def Segment (p : Stream) (i n : ℕ) : Prop := ∀ k, i ≤ k → k < i+n → Covered (p.row k)

theorem join {p : Stream} {i a b : ℕ} (x : Segment p i a)
    (y : Segment p (i+a) b) : Segment p i (a+b) :=
  fun k l h => if e : k < i+a then x _ l e else y _ (Nat.le_of_not_gt e) (by omega)

def batch (p : Stream) (i : ℕ) : List ℕ → Bool
  | [] => true
  | w :: rest => (frcN (p.row i) fun g => accept g w) && batch p (i+1) rest

theorem verified (p : Stream) : ∀ (i : ℕ) (data : List ℕ),
    batch p i data = true → Segment p i data.length
  | i, [], _ => fun k lo hi => False.elim (by simp at hi; omega)
  | i, w :: xs, h =>
    have hh : accept (p.row i) w = true ∧ batch p (i+1) xs = true :=
      (Bool.and_eq_true _ _).mp h
    fun k lo hi => if e : k = i then e.symm ▸ sound hh.1
      else verified p (i+1) xs hh.2 k (by omega) (by simp at hi; omega)

end
end T22.Census.Hybrid
