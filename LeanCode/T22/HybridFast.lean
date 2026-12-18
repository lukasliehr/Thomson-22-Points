import T22.SiteFastBank

/-! Stream verification with the smaller vertex table. -/
namespace T22.Census.Hybrid
open CAP Rank Rank.Direct
noncomputable section

def Proved (p : Stream) (i n : ℕ) : Prop :=
  ∀ k, i ≤ k → k < i+n → ValidCounts (p.row k) → Covered (p.row k)

theorem Segment.promote {p : Stream} {i n : ℕ} (h : Segment p i n) : Proved p i n :=
  fun k hk hl _ => h k hk hl

theorem Proved.join {p : Stream} {i a b : ℕ} (x : Proved p i a)
    (y : Proved p (i+a) b) : Proved p i (a+b) :=
  fun k l h => if e : k < i+a then x _ l e else y _ (Nat.le_of_not_gt e) (by omega)

namespace Fast

def accept (q w : ℕ) : Bool :=
  if Nat.blt w small then Site.Fast.passed q w
  else if Nat.blt w big then
    Nat.blt (Nat.sub w small) residual.size && Nat.beq (residual.row (Nat.sub w small)) q
  else frcN (widen (Nat.shiftRight w 2310)) fun x =>
    Row.check ⟨q,x,Nat.land w (mask 2310)⟩

theorem sound {q w : ℕ} (h : accept q w = true) (v : ValidCounts q) : Covered q :=
  if a : Nat.blt w small = true then
    Or.inr (Or.inl ⟨w, Site.Fast.sound v (by simpa only [accept,if_pos a] using h)⟩)
  else Hybrid.sound (w := w) (by simpa only [Hybrid.accept,accept,if_neg a] using h)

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

end Fast
end
end T22.Census.Hybrid
