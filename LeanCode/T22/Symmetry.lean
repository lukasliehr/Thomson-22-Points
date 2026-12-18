import T22.SymFrame
import T22.SymAdmissible

/-! The finite frame table parametrizes all symmetries of the candidate.
Cramer's rule makes the frame action faithful, following the argument
for the antipodal frame in Thomson18.Geometry. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Sym
open Face

abbrev Stabilizer (s : ℝ) :=
  {g : Orth | Set.range (g ∘ P s) = Set.range (P s)}

def realize (s : ℝ) (u : Code) : Stabilizer s :=
  ⟨(motion u).iso,
    (congrArg Set.range (show (motion u).iso ∘ P s = P s ∘ (motion u).perm from
      funext ((motion u).apply_P s))).trans ((motion u).perm.surjective.range_comp _)⟩

variable {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000))

include hs in
theorem realize_inj : Function.Injective (realize s) :=
  fun u v huv =>
    have eq (i : Label) : (motion u).perm i = (motion v).perm i :=
      (admissible_P hs).1 <| ((motion u).apply_P s i).symm.trans
        ((congrArg (fun g : Stabilizer s => g.val (P s i)) huv).trans
          ((motion v).apply_P s i))
    frame_unique u v (Prod.ext (eq 0) (Prod.ext (eq 6) (eq 13)))

theorem orth_ext {Q R : Orth} (a b c : V) (hd : 0 < det a b c)
    (ha : Q a = R a) (hb : Q b = R b) (hc : Q c = R c) : Q = R :=
  have step (T : Orth) (w x : V) : ⟪T.symm w,x⟫ = ⟪w,T x⟫ :=
    T.symm.inner_map_eq_flip w x
  have eq {p : V} (h : Q p = R p) (w : V) :
      ⟪Q.symm w,p⟫ = ⟪R.symm w,p⟫ :=
    (step Q w p).trans ((congrArg (fun v : V => ⟪w,v⟫) h).trans (step R w p).symm)
  LinearIsometryEquiv.ext fun x => ext_inner_left ℝ fun w =>
    calc
      ⟪w,Q x⟫ = ⟪Q.symm w,x⟫ := (step Q w x).symm
      _ = ⟪R.symm w,x⟫ := mul_left_cancel₀ hd.ne' <| by
        rw [cramer (Q.symm w) x a b c, cramer (R.symm w) x a b c, eq ha, eq hb, eq hc]
      _ = ⟪w,R x⟫ := step R w x

theorem image_label (g : Stabilizer s) (a : Label) : ∃ i, P s i = g.val (P s a) :=
  g.property.le (Set.mem_range_self (f := g.val ∘ P s) a)

include hs in
theorem image_near (g : Stabilizer s) {i j a b : Label}
    (hi : P s i = g.val (P s a)) (hj : P s j = g.val (P s b)) :
    near i j a b = true :=
  have he : ⟪P s i,P s j⟫ = ⟪P s a,P s b⟫ := by rw [hi,hj,g.val.inner_map_map]
  have h₁ := abs_le.mp (dot_bound (cells hs) i j)
  have h₂ := abs_le.mp (dot_bound (cells hs) a b)
  have h : |(approx i j : ℝ) - (approx a b : ℝ)| ≤ 120000 :=
    abs_le.mpr ⟨by linarith only [h₁.2,h₂.1,he], by linarith only [h₁.1,h₂.2,he]⟩
  decide_eq_true (by exact_mod_cast h : |approx i j - approx a b| ≤ 120000)

include hs in
theorem realize_surj : Function.Surjective (realize s) :=
  fun g =>
    have ⟨i,hi⟩ := image_label g 0
    have ⟨j,hj⟩ := image_label g 6
    have ⟨k,hk⟩ := image_label g 13
    have ⟨u,hu⟩ := frame_match i j (image_near hs g hi hj) k
      (image_near hs g hi hk) (image_near hs g hj hk)
    have h₀ : (motion u).perm 0 = i := congrArg Prod.fst hu
    have h₆ : (motion u).perm 6 = j := congrArg (fun t => t.2.1) hu
    have h₁₃ : (motion u).perm 13 = k := congrArg (fun t => t.2.2) hu
    ⟨u, Subtype.ext (orth_ext (Q := (motion u).iso) (R := g.val) _ _ _
      (det_pos (cells hs) 0 6 13 frame_det)
      (((motion u).apply_P s 0).trans ((congrArg (P s) h₀).trans hi))
      (((motion u).apply_P s 6).trans ((congrArg (P s) h₆).trans hj))
      (((motion u).apply_P s 13).trans ((congrArg (P s) h₁₃).trans hk)))⟩

end T22.Sym

namespace T22

theorem card_symmetries {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    Nat.card {g : V ≃ₗᵢ[ℝ] V | Set.range (g ∘ P s) = Set.range (P s)} = 24 :=
  (Nat.card_congr (Equiv.ofBijective (Sym.realize s)
    ⟨Sym.realize_inj hs, Sym.realize_surj hs⟩)).symm.trans
      (by simp [Sym.Code, Nat.card_eq_fintype_card])

end T22
