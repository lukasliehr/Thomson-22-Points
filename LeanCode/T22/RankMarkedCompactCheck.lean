import T22.RankMarkedCompactCore

/-! A triple has either a direct signed c_comparison or no active term.
On a face check all allowed choices of the weak diagonal. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory
open CAP.Enum
open Moment.MarkCharge

variable (g : Marked)

def c_bent (i j k : Label) : Entry :=
  let u := Case.tilt (product g.slim g.word i j 0)
  let v := Case.tilt (product g.slim g.word i k 1)
  let w := Case.tilt (product g.slim g.word j k 2)
  (Kronecker.det u v w).times (g.c_sq (lookup g.squareIndex i j k.val+8) 7)

def c_pay (a : Entry) (c : ℕ) : Bool :=
  Digits.check g.slim g.slim.slots a &&
    decide (((c:ℤ)-2^127)*a.den ≤ 10^30 * Digits.score g.slim.W g.slim.slots a.num)

variable (b : Bank) (E : Extra)

def c_first (i j k : Label) :=
  (g.c_difference i j k).plus (pack3 g.slim (adjust b i j k))

def c_free (i j k : Label) : Bool :=
  Nat.beq (adjust b i j k) 0 &&
  (Nat.ble (g.led.net i.val j.val k.val) (2^127) &&
  (Nat.beq (g.shareWord i j k) 0 &&
  (Nat.beq (g.shareWord i k j) 0 &&
  (Nat.beq (g.shareWord j k i) 0 &&
  (g.nilRoot i j k && (g.nilRoot j i k && g.nilRoot k i j))))))

theorem free_ok {i j k : Label} (h : g.c_free b i j k = true) : g.free b i j k = true := by
  simp only [c_free,Bool.and_eq_true] at h
  obtain ⟨a,h₀,h₁,h₂,h₃,r₁,r₂,r₃⟩ := h
  simp only [free,Bool.and_eq_true]
  exact ⟨a,h₀,h₁,h₂,h₃,g.nilRoot_ok r₁,g.nilRoot_ok r₂,g.nilRoot_ok r₃⟩

def c_weakTerm (i j k : Label) : Option (Fin 3) → Entry
  | none => integer 0
  | some p => pack3 g.slim (weakAdjust b i j k p)

def c_tested (i j k : Label) (p : Option (Fin 3)) : Bool :=
  !allowed g.word i j k p ||
  g.c_pay ((((g.c_first b i j k).minus (g.c_bent i j k)).plus
      (g.c_weakTerm b i j k p)).plus (E.pack g.slim g.q g.word i j k p))
    (g.led.net i.val j.val k.val)

def c_pass (i j k : Label) : Bool :=
  if Strong.face g.q i j k then
    g.c_tested b E i j k none &&
     (g.c_tested b E i j k (some 0) &&
      (g.c_tested b E i j k (some 1) && g.c_tested b E i j k (some 2)))
  else wzero b i j k && (g.c_free b i j k ||
    g.c_pay (g.c_first b i j k) (g.led.net i.val j.val k.val))

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
variable (g : Marked) (b : Bank) (E : Extra)

def c_column (i j : ℕ) : Bool :=
  allBelow (fun k => !Nat.blt j k || g.c_pass b E (Fin.ofNat 22 i) (Fin.ofNat 22 j)
    (Fin.ofNat 22 k)) 22

def c_layer (i : ℕ) : Bool :=
  allBelow (fun j => !Nat.blt i j || g.c_column b E i j) 22

def c_Scan := Rank.Scalar.span (fun i => g.c_layer b E i = true) 0 20

theorem c_scanned (h : g.c_Scan b E) (i j k : Label)
    (ij : i < j) (jk : j < k) : g.c_pass b E i j k = true := by
  have a : i.val < j.val := ij
  have c : j.val < k.val := jk
  have d : k.val < 22 := k.isLt
  have H := Rank.Scalar.span.get (i := i.val) h (Nat.zero_le _) (by omega)
  have H' : g.c_column b E i j = true := by
    simpa only [Nat.blt_eq.mpr a,Bool.not_true,Bool.false_or] using
      (allBelow_iff _ _).mp H j.val j.isLt
  simpa only [Nat.blt_eq.mpr c,Bool.not_true,Bool.false_or,Fin.ofNat,
    Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt k.isLt] using!
      (allBelow_iff _ _).mp H' k.val d

end T22.Labelled.Seal.Marked

noncomputable section
namespace T22.Labelled.Seal.Marked
open CAP.Enum Moment.MarkCharge
theorem trim_ok (g : Marked) (b : Bank) (E : Extra) (i : ℕ) (hl : i < 20)
    (h : Rank.Scalar.span (fun j => g.c_column b E i j = true) (i+1) (20-i)) :
    g.c_layer b E i = true :=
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
