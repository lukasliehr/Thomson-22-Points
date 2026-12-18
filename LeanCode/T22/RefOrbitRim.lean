import T22.RefOrbitBonus

/-! Three representative faces account for all weak-edge slope prices.
Reindex each incidence separately, then use both opposite vertices
of the same physical edge in the sum of the two rim inequalities. -/
noncomputable section
namespace T22.WeakOrbit
open Census Rank.Labels Moment.Rim Finset
open scoped RealInnerProductSpace Classical

def neighbor (k : Fin 4) (b : Bool) : L := if b then ![4,21,3,21] k else ![2,14,1,7] k

def wing (k : Fin 4) (b : Bool) : Tri :=
  ((marked k).1,(marked k).2,neighbor k b)

theorem faces : ∀ k b, face (wing k b) = true := by decide +kernel
theorem different : ∀ k, neighbor k false ≠ neighbor k true := by decide +kernel

def left (Y : Config) (k : Fin 4) (b : Bool) :=
  mean Y fun X => slopeAt X (wing k b) 0

theorem two_wings {Y : Config} {k : Fin 4} (h : Live k Y) (j : Fin 4) :
    0 ≤ left Y j false + left Y j true := by
  rw [left,left,← mean_add,← mean_const Y 0]
  apply mean_mono
  intro g
  let X := Y ∘ sample g
  have hX := h.shift g
  change 0 ≤ slopeAt X (wing j false) 0 + slopeAt X (wing j true) 0
  by_cases hx : inserted X (marked j)
  · have a : liveSide X (wing j false) 0 := hx
    have b : liveSide X (wing j true) 0 := hx
    rw [slopeAt,slopeAt,if_pos a,if_pos b]
    exact (Moment.Rim.paired hX.s hX.c.gaps hX.f (faces j false)
      (faces j true) (different j) hx.2).degree2
  · have a : ¬ liveSide X (wing j false) 0 := hx
    have b : ¬ liveSide X (wing j true) 0 := hx
    rw [slopeAt,slopeAt,if_neg a,if_neg b,zero_add]

def lines (g : G) (e f : Edge) : Prop := shift e g = f ∨ shift e g = f.swap
instance (g : G) (e f : Edge) : Decidable (lines g e f) := by unfold lines;infer_instance

def matchesWing (g : G) (u : Tri) (i : Axis) (v : Tri) : Prop :=
  lines g (side u i) (side v 0) ∧
    ((lines g (side u (i+1)) (side v 1) ∧ lines g (side u (i+2)) (side v 2)) ∨
     (lines g (side u (i+1)) (side v 2) ∧ lines g (side u (i+2)) (side v 1)))

instance (g : G) (u : Tri) (i : Axis) (v : Tri) : Decidable (matchesWing g u i v) :=
  by unfold matchesWing; infer_instance

theorem along {g : G} {e f : Edge} (h : lines g e f) (Y : Config) :
    t (Y ∘ sample g) e = t Y f :=
  fits_product (w := 0) ⟨h,by simp [Labelled.Seal.Marked.tag,CAP.slot]⟩ Y

theorem rim_swap (a b c : ℝ) : Moment.Rim.P a b c = Moment.Rim.P a c b :=
  by unfold Moment.Rim.P gap; ring

def flow (Y : Config) (u : Tri) (i : Axis) := mean Y (fun X => slopeAt X u i)

theorem transit (Y : Config) (u : Tri) (i : Axis) (k : Fin 4) (b : Bool)
    (g : G) (h : matchesWing g u i (wing k b)) :
    flow Y u i = left Y k b := by
  rw [flow,← mean_move _ _ g,left]
  apply congrArg (mean Y)
  funext X
  have hv : liveSide (X ∘ sample g) u i ↔ liveSide X (wing k b) 0 :=
    inserted_move (w:=0) ⟨h.1,by simp [Labelled.Seal.Marked.tag,CAP.slot]⟩ X
  rw [slopeAt,slopeAt,hv,along h.1]
  rcases h.2 with f|f
  · rw [along f.1,along f.2]; rfl
  · rw [along f.1,along f.2,rim_swap]; rfl

def aFace : Tri := (0,2,3)
def bFace : Tri := (0,2,1)
def cFace : Tri := (15,20,14)

theorem slopes_positive {Y : Config} {k : Fin 4} (h : Live k Y) :
    0 ≤ flow Y aFace 1 ∧ 0 ≤ flow Y aFace 2 ∧
    0 ≤ 2 * flow Y aFace 0 + flow Y bFace 0 + flow Y bFace 1 ∧
    0 ≤ 3 * flow Y bFace 2 + flow Y cFace 0 + flow Y cFace 1 + flow Y cFace 2 := by
  have e := two_wings h
  refine ⟨?_,?_,?_,?_⟩
  · have h := e 0
    rw [←transit Y aFace 1 0 false 0 (by decide +kernel),
      ←transit Y aFace 1 0 true 3 (by decide +kernel)] at h
    linarith
  · have h := e 3
    rw [←transit Y aFace 2 3 false 6 (by decide +kernel),
      ←transit Y aFace 2 3 true 23 (by decide +kernel)] at h
    linarith
  · rw [transit Y aFace 0 2 true 0 (by decide +kernel),
      transit Y bFace 0 2 false 0 (by decide +kernel),
      transit Y bFace 1 2 false 1 (by decide +kernel)]
    linarith only [e 2]
  · rw [transit Y bFace 2 1 true 20 (by decide +kernel),
      transit Y cFace 0 1 false 0 (by decide +kernel),
      transit Y cFace 1 1 false 11 (by decide +kernel),
      transit Y cFace 2 1 false 9 (by decide +kernel)]
    linarith only [e 1]

end T22.WeakOrbit
