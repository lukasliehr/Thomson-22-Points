import T22.HybridFast
import T22.RankRoll

/-! Each packed record refers to the exact underlying graph.
Use the whole-matrix reversal for the exceptional rank records. -/
namespace T22.Census.Hybrid.Roll
open CAP Rank Rank.Direct
noncomputable section

def accept (q w : ℕ) : Bool :=
  if Nat.blt w small then Site.Fast.passed q w
  else if Nat.blt w big then
    Nat.blt (Nat.sub w small) residual.size && Nat.beq (residual.row (Nat.sub w small)) q
  else frcN (widen (Nat.shiftRight w 2310)) fun x =>
    Reverse.check ⟨q,x,Nat.land w (mask 2310)⟩

theorem sound {q w : ℕ} (h : accept q w = true) (v : ValidCounts q) : Covered q :=
  if a : Nat.blt w small = true then
    Or.inr (Or.inl ⟨w, Site.Fast.sound v (by simpa only [accept,if_pos a] using h)⟩)
  else if b : Nat.blt w big = true then
    Hybrid.sound (w := w) (by simpa only [Hybrid.accept,accept,if_neg a,if_pos b] using h)
  else Or.inr (.inr ⟨widen (Nat.shiftRight w 2310),Nat.land w (mask 2310),
    Reverse.to_row (by simpa only [accept,if_neg a,if_neg b,
      show ∀ (n : ℕ) (f : ℕ → Bool), frcN n f = f n from fun _ _ => rfl] using h)⟩)

def batch (p : Stream) (i : ℕ) : List ℕ → Bool
  | [] => true
  | w :: rest => (frcN (p.row i) fun g => accept g w) && batch p (i+1) rest

theorem verified (p : Stream) : ∀ (i : ℕ) (data : List ℕ),
    batch p i data = true → Proved p i data.length
  | i, [], _ => fun k lo hi => False.elim (by simp at hi; omega)
  | i, w :: xs, h =>
    have hh : accept (p.row i) w = true ∧ batch p (i+1) xs = true :=
      (Bool.and_eq_true _ _).mp h
    fun k lo hi => if e : k = i then e.symm ▸ sound hh.1
      else verified p (i+1) xs hh.2 k (by omega) (by simp at hi; omega)

end
end T22.Census.Hybrid.Roll
