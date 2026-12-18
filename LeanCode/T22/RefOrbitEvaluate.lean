import T22.RefOrbitKernel

/-! Each check uses just one orientation of a triangle. The order of
the product variables for the angular kernel is justified by the
certificate's actual action on the three sides. -/
noncomputable section
namespace T22.WeakOrbit
open Census Labelled Labelled.Kronecker Entry MvPolynomial Finset
open Labelled.Seal (pairLayout)
open Labelled.Seal.Marked (segment product product_eq tag)
open scoped RealInnerProductSpace

def band (w : ℕ) (e : Edge) := segment w e.1 e.2
def coord (w : ℕ) (Y : Config) (e : Edge) := (band w e).coord (t Y e)
def vector (w : ℕ) (Y : Config) (u : Tri) : Vector3 := fun i => coord w Y (side u i)

variable {e f : Edge} {s : G} {w : ℕ} {Y : Config}
theorem fits_product (h : fits w e f s) (Y : Config) :
    t (Y ∘ sample s) e = t Y f := by
  change t Y (shift e s) = _
  rcases h.1 with z | z
  · rw [z]
  · rw [z]; exact real_inner_comm _ _

theorem fits_band (h : fits w e f s) : band w e = band w f :=
  let seg : ℕ → Span := fun i =>
    let b := (Moment.Interval.entry i).box
    ⟨b.lo,b.hi,b.nonempty⟩
  congrArg seg h.2

theorem fits_coord (h : fits w e f s) (Y : Config) :
    coord w (Y ∘ sample s) e = coord w Y f := by
  rw [coord,coord,fits_product h,fits_band h]

theorem fits_distinct (h : fits w e f s) (hn : f.1 ≠ f.2) : e.1 ≠ e.2 := by
  have a : (shift e s).1 ≠ (shift e s).2 := h.1.elim
    (fun h => h.symm ▸ hn) (fun h => h.symm ▸ hn.symm)
  exact fun b => a (congrArg (action s) b)

theorem fits_axis (h : fits w e f s) (Y : Config) {x : Vector3} {i : Axis}
    (hx : x i = coord w Y f) :
    eval x ((band w f).affine i) = t (Y ∘ sample s) e :=
  ((band w f).eval_affine hx).trans (fits_product h Y).symm

namespace Local
variable {g : Chart} {r : Local} {k : Fin 4}

theorem validSide (h : r.aligned g.word = true) (i : Axis) :
    (side r.point i).1 ≠ (side r.point i).2 ∧
    fits g.word (side r.point i) (r.bill i).key (r.bill i).g :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 i

theorem cube (h : r.aligned g.word = true) (s : Live k Y) (hw : g.word = word k) :
    Cube (vector g.word Y r.point) :=
  fun i => (band g.word (side r.point i)).cube
    (by rw [hw]; exact s.product _ _ (validSide h i).1)

theorem product_at (g : Chart) (r : Local) (Y : Config) (i : Axis) :
    At g.layout.p (vector g.word Y r.point) (r.a g i) (t Y (side r.point i)) :=
  ⟨_,product_eq _ _ _ _ _,(band g.word _).eval_affine rfl⟩

def source (g : Chart) (Y : Config) (v : Tri) :=
  g.forms.roots Y v.1 v.2.1 v.2.2

theorem route_eval (ok : validStore g.rows = true) (h : r.aligned g.word = true)
    (Y : Config) (u : Route) (hu : u ∈ r.routes) :
    At g.layout.p (vector g.word Y r.point) (r.root g u)
      (source g (Y ∘ sample u.g) u.src) :=
  have he : u.correct g.word r.point :=
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 u hu)
  let A := fun i => (band g.word (side r.point (u.map i))).affine (u.map i)
  have hm (i : Axis) : Models g.layout.p (r.a g (u.map i)) (A i) :=
    product_eq _ _ _ _ _
  have e (i : Axis) : eval (vector g.word Y r.point) (A i) =
      t (Y ∘ sample u.g) (side u.src i) :=
    fits_axis (he i) Y rfl
  have hx (i : Axis) : g.Good g.layout.p (side u.src i).1 (side u.src i).2
      (variableAt g.layout.p (u.map i)) (A i) :=
    have e' : (side u.src i).1 ≠ (side u.src i).2 :=
      fits_distinct (he i) (validSide h _).1
    by dsimp only [A]; rw [← fits_band (he i)]; exact g.at_axis _ e' _
  ⟨_,g.mixed_eq ok (hm 0) (hm 1) (hm 2) (hx 0) (hx 1),
    g.forms.eval_rootPoly _ _ _ _ _ (e 0) (e 1) (e 2)⟩

end Local

namespace Group
def source (g : Chart) (Y : Config) (e : Edge) :=
  K (g.forms.roots Y) (g.forms.shares Y) (g.forms.zonal Y)
    (extras Chart.Zero Y) e.1 e.2

theorem eval_full {g : Chart} {r : Group} (ok : validStore g.rows = true)
    (ha : admissible Y)
    (h : ∀ a ∈ r.inputs, a.1.1 ≠ a.1.2 ∧ fits g.word a.1 r.key a.2)
    {x : Vector3} (hx : x 0 = coord g.word Y r.key) :
    At pairLayout x (r.fullCost g) (r.inputs.map (fun a => source g (Y ∘ sample a.2) a.1)).sum :=
  collect_at r.inputs fun a ha' =>
    let ⟨ne,he⟩ := h a ha'
    have ht : admissible (Y ∘ sample a.2) :=
      admissible_congruent ⟨LinearIsometryEquiv.refl ℝ V,sample a.2,fun _ => rfl⟩ ha
    have hc : g.Good pairLayout a.1.1 a.1.2 (variableAt pairLayout 0)
        ((band g.word r.key).affine 0) :=
      by rw [← fits_band he]; exact g.at_axis _ ne _
    ⟨_,g.kAt_eq ok (product_eq pairLayout _ _ _ _) hc,
      g.forms.eval_pairPoly _ ht x _ _ (fits_axis he Y hx)⟩

end Group
end T22.WeakOrbit
