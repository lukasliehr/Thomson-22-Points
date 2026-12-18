import T22.RankMarkedScan
noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
theorem column_ok (g : Marked) (b : Bank) (E : Extra) (i : ℕ) (hl : i < 20)
    (h : Rank.Scalar.span (fun j => g.column b E i j = true) (i+1) (20-i)) :
    g.layer b E i = true :=
  (allBelow_iff _ _).mpr fun j hj => by
    by_cases ht : i < j
    · apply Bool.or_eq_true_iff.mpr
      right
      by_cases hu : j < 21
      · exact Rank.Scalar.span.get h ht (by omega)
      · exact (allBelow_iff _ _).mpr fun k hk => by simp [show Nat.blt j k = false from
          Bool.eq_false_iff.mpr (fun e => (Nat.not_lt.mpr (by omega : k ≤ j)) (Nat.blt_eq.mp e))]
    · simp [Bool.eq_false_iff.mpr (show ¬ Nat.blt i j = true from mt Nat.blt_eq.mp ht)]
end T22.Labelled.Seal.Marked
