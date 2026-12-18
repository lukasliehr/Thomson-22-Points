import T22.ParamBridge
import T22.ParamDigits

/-! One-dimensional critical point and energy enclosures for the 22-point candidate.
Lean4CAP's two-jet checker proves positive second derivative on a ball containing
[.1996, .1998] and opposite derivative signs at dyadic points strictly inside
the requested decimal bracket. The interval checker bounds the energy on the
entire decimal bracket. -/

noncomputable section
namespace T22
namespace Param
open CAP.Interval

theorem output_eq : (fun s : ℝ => (sem cfg prog [s]).getD out 0) = reduced :=
  funext sem_eq

theorem energy_bracket {s : ℝ} (h : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) :
    E₀ < reduced s ∧ reduced s < E₀ + 1 / 10^100 :=
  let h' := CAP.Interval.check_sound cfg prog narrow pack 1 [(out,lower,upper)] energyCheck
    [s] rfl (packed (narrowEnc h)) (out,lower,upper) (List.mem_cons_self)
  ⟨(eLo.trans_le h'.1).trans_eq (sem_eq s), (sem_eq s).symm.trans_lt (h'.2.trans_lt eHi)⟩

theorem reduced_stationary :
    ∃ s : ℝ, val left < s ∧ s < val right ∧ HasDerivAt reduced 0 s ∧
      ∀ t : ℝ, enc center radius t → HasDerivAt reduced 0 t → t = s :=
  output_eq ▸ CAP.Root.stationary_sound cfg prog out center radius left right wid lw rw rootCheck

theorem transfer (hF : ∀ s, F s = reduced s) {x : ℝ} :
    HasDerivAt F 0 x ↔ HasDerivAt reduced 0 x :=
  iff_of_eq (congrArg (fun f : ℝ → ℝ => HasDerivAt f 0 x) (funext hF))

end Param

open Param in
theorem parameter (hF : ∀ s, F s = reduced s) :
    ∃ s : ℝ, critical s ∧ (∀ t : ℝ, critical t → t = s) ∧
      s₀ < s ∧ s < s₀ + 1 / 10^104 ∧ E₀ < F s ∧ F s < E₀ + 1 / 10^100 :=
  reduced_stationary.elim fun s hs =>
    let a := sLo.trans hs.1
    let b := hs.2.1.trans sHi
    let e := energy_bracket (s := s) ⟨a.le,b.le⟩
    ⟨s, ⟨⟨subLo.trans a.le, b.le.trans subHi⟩, (transfer hF).mpr hs.2.2.1⟩,
      fun t ht => hs.2.2.2 t (wideEnc ht.1) ((transfer hF).mp ht.2),
      a, b, e.1.trans_eq (hF s).symm, (hF s).trans_lt e.2⟩

end T22
#print axioms T22.parameter
