import T22.RefOrbitLocal

noncomputable section
namespace T22.WeakOrbit
open Census Labelled Labelled.Kronecker Entry Finset MvPolynomial
open Labelled.Seal (pairLayout pairSound)
open Labelled.Seal.Marked (tag product_eq)
open scoped RealInnerProductSpace Classical

def edgePrice (Y : Config) (e : Edge) := ‖Y e.1 - Y e.2‖⁻¹

theorem fits_price {w : ℕ} {e f : Edge} {s : G} (h : fits w e f s) (Y : Config) :
    edgePrice (Y ∘ sample s) e = edgePrice Y f := by
  change edgePrice Y (shift e s) = _
  rcases h.1 with z|z
  · rw [z]
  · rw [z]; exact congrArg (·⁻¹) (norm_sub_rev _ _)

namespace Group
variable {g : Chart} {k : Fin 4} {Y : Config} {r : Group} {bonus : ℤ} {l : List Bill}

def raw (g : Chart) (Y : Config) (e : Edge) :=
  edgePrice Y e - source g Y e

def gain (g : Chart) (Y : Config) (r : Group) :=
  (r.inputs.map fun u => raw g (Y ∘ sample u.2) u.1).sum

def projected (k : Fin 4) (bonus : ℤ) (Y : Config) (r : Group) :=
  if inserted Y r.key then
    (if r.key = marked k then (r.inputs.length : ℝ) * wage bonus else 0) else 0

def payment (g : Chart) (l : List Bill) (Y : Config) (r : Group) :=
  ((filter l r.key).map (Bill.demand g Y)).sum

theorem gain_eq (g : Chart) (Y : Config) (r : Group)
    (h : ∀ a ∈ r.inputs, a.1.1 ≠ a.1.2 ∧ fits g.word a.1 r.key a.2) :
    gain g Y r = r.inputs.length * edgePrice Y r.key -
      (r.inputs.map fun u => source g (Y ∘ sample u.2) u.1).sum := by
  have e (v : List (Edge × G)) (hv : ∀ i ∈ v, fits g.word i.1 r.key i.2) :
      (v.map fun u => raw g (Y ∘ sample u.2) u.1).sum = v.length * edgePrice Y r.key -
        (v.map fun u => source g (Y ∘ sample u.2) u.1).sum := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
        ih (fun j hj => hv j (List.mem_cons_of_mem _ hj)),raw,
        fits_price (hv i List.mem_cons_self)]
      simp only [List.length_cons,Nat.cast_succ]
      ring
  exact e _ fun i hi => (h i hi).2

theorem chord_at (g : Chart) (r : Group) (ha : admissible Y) (ne : r.key.1 ≠ r.key.2)
    {x : Vector3} (hx : Cube x) (h : x 0 = coord g.word Y r.key) :
    ∃ a, At pairLayout x (r.chord g) a ∧ a ≤ r.inputs.length * edgePrice Y r.key :=
  let e := r.key
  let D := ‖Y e.1 - Y e.2‖
  have hd : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr (ha.1.ne ne))
  have ht : D^2 = 2 - 2 * eval x ((band g.word e).affine 0) :=
    by rw [(band g.word e).eval_affine h]; exact chord_sq ha _ _
  have he := Seal.Marked.Minor.quote_bound g.word e.1 e.2 hx hd ht
  have hm : At pairLayout x (rat (Int.ofNat r.inputs.length) 2) (r.inputs.length / (2:ℝ)) :=
    (At.rat _ _ (by decide)).cong (by simp)
  ⟨_,hm.times ⟨_,Seal.Marked.Minor.quote_eq _ _ ,rfl⟩,
    (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ r.inputs.length/2)).trans_eq
      (by change (r.inputs.length:ℝ)/2*(2*D⁻¹) = r.inputs.length*D⁻¹;ring)⟩

theorem twoSides_nn {P : CAP.Wsos.Params} {x : Vector3} {u : Entry} {a : ℝ}
    (h : At P x u a) (ha : |a| ≤ 1) (n : ℕ) (v : List (List ℕ)) :
    NN P x (twoSides u n v) :=
  have e := abs_le.mp ha
  NN.plus (NN.times ⟨_,At.one.minus h, sub_nonneg.mpr e.2⟩ (positive_one _ _ h))
    (NN.times ⟨_,At.one.plus h,by linarith only [e.1]⟩ (positive_one _ _ h))

theorem restricted_nn (g : Chart) (h : Live k Y) (hc : inserted Y r.key)
    {x : Vector3} (hx : x 0 = coord g.word Y r.key) :
    NN pairLayout x (restricted (weakAxis (r.normPair g)) r.part) :=
  let z := t Y r.key
  let w := 1000000/70011 * z - 404989/70011
  have ht : At pairLayout x (r.normPair g) z :=
    ⟨_,product_eq _ _ _ _ _,(band g.word _).eval_affine hx⟩
  have hw : At pairLayout x (weakAxis (r.normPair g)) w :=
    (((At.rat 1000000 70011 (by decide)).times ht).minus (At.rat 404989 70011 (by decide))).cong
      (by norm_num [w])
  have h₁ : 0.334978 ≤ z := h.s.edgeLo _ _ hc.1
  have h₂ : z < 0.475 := hc.2
  have he : |w| ≤ 1 := by unfold w; rw [abs_le]; constructor <;> linarith only [h₁,h₂]
  NN.plus (twoSides_nn hw he _ _) (positive_one _ _ hw)

theorem fixed_bound {c : Bool} {x : Vector3} {v : ℝ}
    (h : At pairLayout x (r.amount g k bonus l c) v) (hx : Cube x)
    (hp : r.fixed g k bonus l c = true) : wage r.due ≤ v := by
  unfold fixed at hp
  dsimp only at hp
  split at hp
  · exact price_bound pairSound hx h hp
  · let p := (r.base.getD 2 []).getD 0 0
    have H := Seal.Case.debit_le p hx
    have G : At pairLayout x (Seal.Case.rounded p) (eval x (Seal.Case.tailPoly p)) :=
      ⟨_,Seal.Case.rounded_eq p,rfl⟩
    have J : At pairLayout x (rat (Seal.Case.debit p) (2^72)) ((Seal.Case.debit p:ℝ)/2^72) :=
      (At.rat _ _ (by decide)).cong (by simp only [Nat.cast_pow,Nat.cast_ofNat])
    exact (price_bound pairSound hx ((h.minus G).plus J) hp).trans (by linarith only [H])

theorem checked (ok : validStore g.rows = true) (hw : g.word = word k) (h : Live k Y)
    (hr : r.accept g k bonus l = true) :
    wage r.due + payment g l Y r + projected k bonus Y r ≤ gain g Y r := by
  obtain ⟨h₀,cut⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨h₁,full⟩ := Bool.and_eq_true_iff.mp h₀
  obtain ⟨ne,aligned⟩ := Bool.and_eq_true_iff.mp h₁
  have hn : r.key.1 ≠ r.key.2 := of_decide_eq_true ne
  have hh := fun a ha => of_decide_eq_true (List.all_eq_true.mp aligned a ha)
  let x := fun _ : Axis => coord g.word Y r.key
  have hx : Cube x := fun _ => (band g.word r.key).cube (by rw [hw]; exact h.product _ _ hn)
  have hc : x 0 = coord g.word Y r.key := rfl
  let c := decide (inserted Y r.key)
  have ht : r.fixed g k bonus l c = true := by
    by_cases e : inserted Y r.key
    · have hw' : r.weak k = true := eligible h e
      rw [hw',Bool.not_true,Bool.false_or] at cut
      simpa only [c,decide_eq_true e] using cut
    · simpa only [c,decide_eq_false e] using full
  have hv : At pairLayout x (collect (filter l r.key) (fun b => b.get g.degree (variableAt pairLayout 0) c))
      (payment g l Y r) := by
    apply collect_at
    intro b hb
    have he : b.key = r.key := of_decide_eq_true (List.mem_filter.mp hb).2
    rw [Bill.demand,he]
    exact Bill.value_at g _ _ _ _ ((At.axis 0).cong hc) (.inr ⟨decide_eq_true,of_decide_eq_true⟩)
  have he : At pairLayout x (r.charge k bonus)
      (if r.key = marked k then (r.inputs.length:ℝ) * wage bonus else 0) := by
    unfold charge
    split
    · exact (At.integer _).times (scaled_at _)
    · exact At.zero
  have hF := eval_full ok h.s.minimal.1 hh hc
  obtain ⟨v,hv',v₀⟩ := chord_at g r h.s.minimal.1 hn hx hc
  obtain ⟨u,hu',u₀⟩ := twoSides_nn (At.axis (P:=pairLayout) 0) (hx 0) 10 r.base
  rw [gain_eq _ _ _ hh]
  by_cases hc' : inserted Y r.key
  · obtain ⟨z,hz',z₀⟩ := restricted_nn g h hc' hc
    rw [show c = true from decide_eq_true hc'] at hv
    have f₀ := ((((hv'.minus hF).minus hv).minus hu').minus (hz'.plus he))
    have pass : r.fixed g k bonus l true = true := by simpa only [c,decide_eq_true hc'] using ht
    have hl := fixed_bound (g:=g) (k:=k) (r:=r) (bonus:=bonus) (l:=l) (c:=true) f₀ hx pass
    rw [projected,if_pos hc']
    linarith only [hl,u₀,z₀,v₀]
  · rw [show c = false from decide_eq_false hc'] at hv
    have f₀ := ((((hv'.minus hF).minus hv).minus hu').minus At.zero)
    have pass : r.fixed g k bonus l false = true := by simpa only [c,decide_eq_false hc'] using ht
    have hl := fixed_bound (g:=g) (k:=k) (r:=r) (bonus:=bonus) (l:=l) (c:=false) f₀ hx pass
    rw [projected,if_neg hc']
    linarith only [hl,u₀,v₀]

end Group
end T22.WeakOrbit
