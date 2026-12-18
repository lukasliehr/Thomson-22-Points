import T22.SymDet
import T22.FacePlane

/-! The ordered triple (0,6,13) has positive determinant. A symmetry
must preserve its three scalar products. The integer Gram matrix has
error at most 60000 per entry at scale 10^8, so a difference of at most
120000 suffices to list all possible images. Every listed image is
realized by a product of the three signed permutations R,D,H. -/
noncomputable section
namespace T22.Sym
open Face Local

abbrev Orth := V ≃ₗᵢ[ℝ] V
abbrev Code := Fin 3 × Bool × Bool × Bool

structure Motion where
  iso : Orth
  perm : Equiv.Perm Label
  apply_P : ∀ s i, iso (P s i) = P s (perm i)

def Motion.trans (g h : Motion) : Motion :=
  ⟨g.iso.trans h.iso, g.perm.trans h.perm,
   fun s i => (congrArg h.iso (g.apply_P s i)).trans (h.apply_P s (g.perm i))⟩

def idMotion : Motion := ⟨LinearIsometryEquiv.refl ℝ V, Equiv.refl _, fun _ _ => rfl⟩
def rot : Motion := ⟨R,permR,R_P⟩
def flip : Motion := ⟨D,permD,D_P⟩
def swap : Motion := ⟨H,permH,H_P⟩

def turn : Fin 3 → Motion := ![idMotion, rot, rot.trans rot]

def motion (u : Code) : Motion :=
  ((((if u.2.1 then flip else idMotion).trans rot).trans
    (if u.2.2.1 then flip else idMotion)).trans (turn u.1)).trans
    (if u.2.2.2 then swap else idMotion)

def frame (u : Code) : Label × Label × Label :=
  ((motion u).perm 0, (motion u).perm 6, (motion u).perm 13)

def near (i j a b : Label) : Bool :=
  decide (|approx i j - approx a b| ≤ 120000)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem frame_unique : ∀ u v : Code, frame u = frame v → u = v := by decide +kernel

theorem frame_det : 1800000000 < detI 0 6 13 := by decide +kernel

theorem frame_match : ∀ i j : Label, near i j 0 6 = true →
    ∀ k : Label, near i k 0 13 = true → near j k 6 13 = true →
    ∃ u : Code, frame u = (i,j,k) := by decide +kernel

end T22.Sym
