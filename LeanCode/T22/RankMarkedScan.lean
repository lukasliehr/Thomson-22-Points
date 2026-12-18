import T22.RankMarkedCheck
import T22.RankSpan

/-! A separate proof checks each ascending triple. All orders at
a fixed pair of first vertices are grouped for kernel evaluation. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
variable (g : Marked) (b : Bank) (E : Extra)

def column (i j : ℕ) : Bool :=
  allBelow (fun k => !Nat.blt j k || g.pass b E (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k)) 22

def layer (i : ℕ) : Bool :=
  allBelow (fun j => !Nat.blt i j || g.column b E i j) 22

def Scan := Rank.Scalar.span (fun i => g.layer b E i = true) 0 20

theorem scanned (h : g.Scan b E) (i j k : Label)
    (ij : i < j) (jk : j < k) : g.pass b E i j k = true := by
  have a : i.val < j.val := ij
  have c : j.val < k.val := jk
  have d : k.val < 22 := k.isLt
  have H := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have H' : g.column b E i j = true := by
    simpa only [Nat.blt_eq.mpr a,Bool.not_true,Bool.false_or] using
      (allBelow_iff _ _).mp H j.val j.isLt
  simpa only [Nat.blt_eq.mpr c,Bool.not_true,Bool.false_or,Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] using!
      (allBelow_iff _ _).mp H' k.val d

end T22.Labelled.Seal.Marked
