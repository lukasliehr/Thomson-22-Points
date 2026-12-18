import T22.SiteFastBank
import T22.SiteResult
import T22.PriceReplay

/-! For a graph, first try a 44-bit choice of vertex shifts. A direct
reference to the open stream must match all 234 graph bits. The third
case is an explicit obligation to provide the price certificate. -/
noncomputable section
namespace T22.Price.Dispatch
open Census CAP CAP.Enum
def refBase : ℕ := 17592186044416
def unresolved : ℕ := 35184372088832

def test (q x : ℕ) : Bool :=
  if Nat.blt x refBase then Site.Fast.passed q x
  else if Nat.blt x unresolved then
    Nat.blt (Nat.sub x refBase) weak.size &&
      Nat.beq (weak.row (Nat.sub x refBase)) q
  else Nat.beq x unresolved

def run (i n data : ℕ) : Bool :=
  allBelow (fun j => frcN (slot 48 data j) fun x =>
    test (split.row (Nat.add i j)) x) n

theorem through {q x : ℕ} {Y : Config} (s : State Y q) (h : test q x = true) :
    x = unresolved ∨ weak.has q :=
  if e : Nat.blt x refBase = true then
    (Site.eliminate s (Site.Fast.sound s.toValidCounts
      (by simpa only [test,if_pos e] using h : Site.Fast.passed q x = true))).elim
  else if r : Nat.blt x unresolved = true then
    have a : Nat.sub x refBase < weak.size ∧ weak.row (Nat.sub x refBase) = q :=
      by simpa only [test,if_neg (show ¬x < refBase from fun t => e (Nat.blt_eq.mpr t)),if_pos (Nat.blt_eq.mp r),Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.sub_eq] using h
    Or.inr ⟨_,a⟩
  else Or.inl (by simpa only [test,if_neg e,if_neg r,Nat.beq_eq] using h)

def Requests (start n data : ℕ) :=
  ∀ j < n, slot 48 data j = unresolved → ∃ w, Valid (split.row (start+j)) w

def Complete (start n : ℕ) :=
  ∀ i, start ≤ i → i < start+n → ∀ Y,
    State Y (split.row i) → Compatible Y (split.row i) → ¬ Full Y (split.row i) →
      weak.has (split.row i)

theorem verified {start n data : ℕ} (h : run start n data = true) (w : Requests start n data) :
    Complete start n :=
  fun i lo hi Y s c hn =>
    have b : i-start < n := by omega
    have d := (allBelow_iff _ _).mp h (i-start) b
    have d' : test (split.row i) (slot 48 data (i-start)) = true :=
      by simpa only [Nat.add_eq,Nat.add_sub_of_le lo,CAP.frcN] using d
    (through s d').elim
      (fun hw =>
        let ⟨v,e⟩ := w _ b hw
        have h' : Valid (split.row i) v := by simpa only [Nat.add_sub_of_le lo] using e
        have a := approved h'
        have r := screen (admissible_stars s c hn) a.stars a.total (checked a.rows s c)
        False.elim ((r.exclude s.minimal.1).not_ge s.bound))
      id

theorem join {i a b : ℕ} (l : Complete i a) (r : Complete (i+a) b) : Complete i (a+b) :=
  fun k lo hi => if h : k < i+a then l k lo h else r k (le_of_not_gt h) (by omega)

end T22.Price.Dispatch
