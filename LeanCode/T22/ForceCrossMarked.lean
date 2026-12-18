import T22.ForceCrossBounds
import T22.ForceReduction
import T22.FaceReduction

/-! The four marked contact geometry at the C06 interface. -/
noncomputable section
namespace T22.ForceCross
open T22.Force

def Marked (Y : Config) (i j k l : Label) : Prop :=
  Constraints (gram Y i j) (gram Y k l)
    (gram Y i k) (gram Y i l) (gram Y j k) (gram Y j l)

def Separated (Y : Config) : Prop :=
  ∀ i j, i ≠ j → gram Y i j ≤ 0.795

def ExcludeMarked : Prop := ∀ (Y : Config), admissible Y → Stationary Y → Separated Y →
  ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Marked Y i j k l → 185.28753615 < energy Y

def arc (x y z : V) : Prop :=
  ∃ a : ℝ, |a| ≤ 1 ∧ blend x y a = ‖blend x y a‖ • z

theorem meet {x y p q z : V} (h : arc x y z) (h' : arc p q z) :
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ crossAt x y p q a b := by
  obtain ⟨a, ha, he⟩ := h
  exact
    let ⟨b,hb,he'⟩ := h'
    ⟨a,b,ha,hb,(congrArg (‖blend p q b‖ • ·) he).trans
      ((smul_comm _ _ z).trans (congrArg (‖blend x y a‖ • ·) he').symm)⟩

theorem no_meet (bound : ExcludeMarked) {Y : Config} (hy : admissible Y) (hs : Stationary Y)
    (hc : Separated Y) (hu : energy Y ≤ 185.28753615)
    {i j k l : Label} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h₁ : 0.470 ≤ gram Y i j) (h₂ : 0.470 ≤ gram Y k l)
    {z : V} (h : arc (Y i) (Y j) z) (h' : arc (Y k) (Y l) z) : False := by
  obtain ⟨a,b,ha,hb,he⟩ := meet h h'
  exact (not_lt.mpr hu) (bound Y hy hs hc i j k l hij hkl hik hil hjk hjl
    (geometry he (hy.2 i) (hy.2 j) (hy.2 k) (hy.2 l) ha hb
      ⟨h₁,(hc i j hij).trans (by norm_num)⟩ ⟨h₂,(hc k l hkl).trans (by norm_num)⟩
      (hc i k hik) (hc i l hil) (hc j k hjk) (hc j l hjl)))


theorem of_arc {x y z : V} (h : Drawing.OnArc x y z) : arc x y z :=
  let ⟨hz,t,r,ht,hu,hr,he⟩ := h
  have h₁ : (1 + (2*t-1))/2 = t := by ring
  have h₂ : (1 - (2*t-1))/2 = 1-t := by ring
  have hb : blend x y (2*t-1) = r • z := by rw [blend,h₁,h₂,he]
  ⟨2*t-1, abs_le.mpr ⟨by linarith, by linarith⟩, by rw [hb, norm_smul, hz, Real.norm_eq_abs, abs_of_pos hr, mul_one]⟩

theorem not_crossing (bound : ExcludeMarked) {Y : Config} (hy : admissible Y)
    (hs : Stationary Y) (hc : Cap Y 0.795) (hu : energy Y ≤ 185.28753615) :
    Drawing.NoCross Y 0.470 :=
  fun i j k l ij ik il jk jl kl h₁ h₂ _ a b =>
    no_meet bound hy hs (fun i j hij => (hc i j hij).le) hu ij kl ik il jk jl h₁ h₂
      (of_arc a) (of_arc b)

end T22.ForceCross

