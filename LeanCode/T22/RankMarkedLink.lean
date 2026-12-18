import T22.RankMarkedSymmetry

/-! A route points directly to a checked ascending source. All
coordinate permutations are explicit. There is no recursion through
certificate pointers. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Factory Fold Moment.MarkCharge CAP.Enum

variable (g : Marked) (M : Bank) (E : Extra) (routes : List ℕ)

def pathKey (i j k : Label) := CAP.slot 18 (routes.getD i.val 0) (j.val*22+k.val)
def src (v : ℕ) : Frame :=
  (Fin.ofNat 22 (CAP.slot 5 (v >>> 3) 2),Fin.ofNat 22 (CAP.slot 5 (v >>> 3) 1),
    Fin.ofNat 22 (CAP.slot 5 (v >>> 3) 0))

def linked (i j k a b c : Label) (x : Frame) :=
  a < b ∧ b < c ∧ pathKey routes a b c = 0 ∧
  Strong.face g.q i j k = false ∧ Strong.face g.q a b c = false ∧
  g.c_free M a b c = false ∧ g.orders ≤ 6 ∧ g.degree ≤ 5 ∧
  adjust M a b c = 0 ∧ adjust M i j k = 0 ∧ wzero M i j k = true ∧
  g.led.net i.val j.val k.val ≤ g.led.net a.val b.val c.val ∧
  g.Pattern x.1 x.2.1 x.2.2 a b c

instance (i j k a b c : Label) (x : Frame) : Decidable (g.linked M routes i j k a b c x) := by
  unfold linked
  infer_instance

def reference (i j k : Label) :=
  let v := pathKey routes i j k
  let x := src v
  if v = 0 then g.batch_pass M E i j k else
    decide (g.linked M routes i j k x.1 x.2.1 x.2.2 (order i j k (v%8)))

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
variable (g : Marked) (b : Bank) (E : Extra) (R : List ℕ)

def ref_column (i j : ℕ) : Bool :=
  allBelow (fun k => !Nat.blt j k || g.reference b E R (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k)) 22

def ref_layer (i : ℕ) : Bool :=
  allBelow (fun j => !Nat.blt i j || g.ref_column b E R i j) 22

def ref_Scan := Rank.Scalar.span (fun i => g.ref_layer b E R i = true) 0 20

theorem ref_scanned (h : g.ref_Scan b E R) (i j k : Label)
    (ij : i < j) (jk : j < k) : g.reference b E R i j k = true := by
  have a : i.val < j.val := ij
  have c : j.val < k.val := jk
  have d : k.val < 22 := k.isLt
  have H := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have H' : g.ref_column b E R i j = true := by
    simpa only [Nat.blt_eq.mpr a,Bool.not_true,Bool.false_or] using
      (allBelow_iff _ _).mp H j.val j.isLt
  simpa only [Nat.blt_eq.mpr c,Bool.not_true,Bool.false_or,Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] using!
      (allBelow_iff _ _).mp H' k.val d

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
theorem ref_ok (g : Marked) (b : Bank) (E : Extra) (R : List ℕ) (i : ℕ) (hl : i < 20)
    (h : Rank.Scalar.span (fun j => g.ref_column b E R i j = true) (i+1) (20-i)) :
    g.ref_layer b E R i = true :=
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

