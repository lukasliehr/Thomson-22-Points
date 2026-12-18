import T22.LocalBoostPair
import T22.LocalBoostTarget

/-! # Real entry bounds from the interval tests -/
namespace T22.Boost
open scoped RealInnerProductSpace
noncomputable section
variable {X : Config} (b : Bool)

theorem eKr (k l : Fin 3) {x : Ball} {u : ℝ} (h : E x u) :
    E (kr k l x) (if k = l then u else 0) :=
  if he : k = l then by simpa [kr, Nat.beq_eq, he] using h
  else by simpa only [kr, Nat.beq_eq, ← Fin.ext_iff, if_neg he] using e0

theorem eRot (h : Inside X) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) :
    E (rot i k j l) (rotation X i k j l) :=
  eMinus (eKr k l (eProd h i j)) (eTimes (h.1 i l) (h.1 j k))

theorem eRadial (h : Inside X) (i : Label) (k l : Fin 3) (t : Label) :
    E (diagTerm b i k l t) (radialPair b X i k l t) :=
  if he : i = t then by simpa [diagTerm, radialPair, Nat.beq_eq, he] using e0
  else
    let bt := coefficient_bounds b h i t he
    have hp := eMinus (eTimes (eTimes bt.1 (h.1 t k)) (h.1 t l))
      (eKr k l (eTimes (eProd h i t) bt.2))
    by simpa only [diagTerm, radialPair, Nat.beq_eq, ← Fin.ext_iff, if_neg he] using hp

theorem eSum (h : Inside X) (i : Label) (k l : Fin 3) :
    E (bs (diagTerm b i k l) 22) (∑ t, radialPair b X i k l t) :=
  let g (n : ℕ) := if hn : n < 22 then radialPair b X i k l ⟨n,hn⟩ else 0
  have hg : ∀ n, n < 22 → E (diagTerm b i k l n) (g n) :=
    fun n hn => by simpa only [g, dif_pos hn] using eRadial b h i k l ⟨n,hn⟩
  have eq : (∑ t, radialPair b X i k l t) = ∑ n ∈ Finset.range 22, g n :=
    calc
      _ = ∑ t : Label, g t :=
        Finset.sum_congr rfl fun t _ => by simp [g, t.isLt]
      _ = _ := Fin.sum_univ_eq_sum_range g 22
  eq.symm ▸ bs_sound (diagTerm b i k l) g 22 hg

theorem eBlock (h : Inside X) (i : Label) (k : Fin 3) (j : Label) (l : Fin 3) :
    E (block b i k j l)
      (interaction b X i k j l - (if i = j then if k = l then shiftVal b else 0 else 0)) :=
  if he : i = j then
    have hd := eMinus (ePlus (eTimes (eTimes e360 (h.1 i k)) (h.1 i l)) (eSum b h i k l))
      (eKr k l (eShift b))
    by simpa [block, interaction, Nat.beq_eq, he] using hd
  else
    let bt := coefficient_bounds b h i j he
    have hp := ePlus (eTimes (eTimes bt.1 (h.1 j k)) (h.1 i l)) (eKr k l bt.2)
    by simpa only [block, interaction, Nat.beq_eq, ← Fin.ext_iff, if_neg he, sub_zero] using hp

theorem eValue (h : Inside X) (r c : Fin 66) :
    E (value b r c) (H b X r c - if r = c then shiftVal b else 0) :=
  let i := (unstack r).1
  let k := (unstack r).2
  let j := (unstack c).1
  let l := (unstack c).2
  have key : (if i = j then if k = l then shiftVal b else 0 else 0) =
      if r = c then shiftVal b else 0 := by
    simp only [← ite_and, show (i = j ∧ k = l) ↔ r = c from
      Prod.ext_iff.symm.trans unstack.injective.eq_iff]
  have he := ePlus (eRot h i k j l) (eBlock b h i k j l)
  show E (plus (rot i k j l) (block b i k j l))
    (rotation X i k j l + interaction b X i k j l - if r = c then shiftVal b else 0) from
    by simpa only [key, ← add_sub_assoc] using he

end
end T22.Boost

