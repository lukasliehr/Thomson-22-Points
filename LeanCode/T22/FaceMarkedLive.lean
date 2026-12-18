import T22.FaceMarkedTicket
import T22.LocalRimAllowed
import T22.RankSpan
import CAP.Enum.ListSound

/-! A vertex can only be a lost common neighbor when at least one
of the two spokes can be an inserted edge in its exact input band. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

open Rank.Labels Moment.Marked
namespace Piece
variable {Y : Config} {q w : ℕ} {i j : Label}

def offered (q w : ℕ) (i j : Label) := edge q i j && weakOK (tag w i j)
def Exact (Y : Config) (q w : ℕ) := ∀ i j, offered q w i j = true → j ∈ Price.actual Y q i

theorem included (s : Setup Y q w) (h : j ∈ Price.actual Y q i) :
    offered q w i j = true :=
  have e := Price.inserted.mp h
  Bool.and_eq_true_iff.mpr ⟨e.1,(lt_or_gt_of_ne (Price.different e.1)).elim
    (fun l => weak_ok s l e.2) (fun l => by
      have eq : tag w i j = tag w j i := by
        simp only [tag,min_comm i.val j.val,max_comm i.val j.val]
      rw [eq]
      exact weak_ok s l (Price.inserted.mp (Price.reverse.mp h)).2)⟩

def possible (q w : ℕ) (i j t : Label) :=
  edge q t i && edge q t j && (weakOK (tag w t i) || weakOK (tag w t j))

def cap (q w : ℕ) (i j : Label) :=
  Labelled.sum22 fun t => (possible q w i j (vertex t)).toNat

theorem cap_eq (q w : ℕ) (i j : Label) :
    cap q w i j = (univ.filter fun t => possible q w i j t = true).card := by
  have e (v : Label) : vertex v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
  have t (k : Bool) : (k.toNat:ℝ) = if k then 1 else 0 := by cases k <;> simp
  apply Nat.cast_injective (R:=ℝ)
  simp only [cap,sum22_cast,e,t,sum_boole]

theorem path (s : Setup Y q w) {t : Label}
    (h : t ∈ Price.lostSet q (Price.actual Y q) i j) : possible q w i j t = true :=
  let ⟨e,f,z⟩ := Price.mem_lost.mp h
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨e,f⟩,
    Bool.or_eq_true_iff.mpr (z.imp
      (fun u => (Bool.and_eq_true_iff.mp (included s u)).2)
      (fun u => (Bool.and_eq_true_iff.mp (included s u)).2))⟩

theorem cap_bound (s : Setup Y q w) (i j : Label) :
    Price.lost q (Price.actual Y q) i j ≤ cap q w i j := by
  rw [cap_eq]
  exact card_le_card fun _ h => mem_filter.mpr ⟨mem_univ _,path s h⟩

theorem cap_of_exact (s : Setup Y q w) (e : Exact Y q w) (i j : Label) :
    Price.lost q (Price.actual Y q) i j = cap q w i j := by
  refine (cap_bound s i j).antisymm ?_
  rw [cap_eq]
  refine card_le_card fun t h => ?_
  obtain ⟨z,ab⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp h).2
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp z
  exact Price.mem_lost.mpr ⟨u,v,(Bool.or_eq_true_iff.mp ab).imp
    (fun b => e _ _ (Bool.and_eq_true_iff.mpr ⟨u,b⟩))
    (fun b => e _ _ (Bool.and_eq_true_iff.mpr ⟨v,b⟩))⟩

def Required (hard : Bool) (Y : Config) (q w : ℕ) := hard = true → Exact Y q w

end Piece
end T22.Labelled.Seal.Marked
