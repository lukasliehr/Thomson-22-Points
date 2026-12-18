import T22.RefOrbitWeights

noncomputable section
namespace T22.WeakOrbit
open Census Labelled Labelled.Kronecker Entry Finset
open scoped Classical

def Bill.value (g : Chart) (e : Edge) (Y : Config) (b : Bill) :=
  uni b.flat (g.degree + g.degree + 1) (coord g.word Y e) +
    if inserted Y e then uni b.cut 5 (coord g.word Y e) else 0

def Bill.demand (g : Chart) (Y : Config) (b : Bill) := b.value g b.key Y

theorem Bill.transported (g : Chart) (e : Edge) (Y : Config) (b : Bill)
    (h : fits g.word e b.key b.g) :
    mean Y (fun X => b.value g e X) = mean Y (fun X => b.demand g X) := by
  rw [← mean_move Y (fun X => b.value g e X) b.g]
  simp only [demand,value,fits_coord h,inserted_move h]

theorem uncoded (x : ℝ) : uni 0 5 x = 0 := by
  have e (d : ℕ) : coeff 0 d = 0 := by
    rw [coeff,Factory.signed]
    simp [CAP.slot]
  simp [uni,e,wage]

theorem Bill.value_at {P : CAP.Wsos.Params} {x : Vector3} (g : Chart)
    (e : Edge) (Y : Config) (b : Bill) (c : Bool)
    {u : Entry} (hu : At P x u (coord g.word Y e))
    (hc : b.cut = 0 ∨ (inserted Y e ↔ c = true)) :
    At P x (b.get g.degree u c) (b.value g e Y) := by
  apply At.plus (uni_at b.flat _ hu)
  cases c
  · simp only [Bool.false_eq_true,iff_false] at hc
    rcases hc with h | h
    · rw [h,uncoded,ite_self]; exact At.zero
    · rw [if_neg h]; exact At.zero
  · simp only [iff_true] at hc
    have hm := uni_at b.cut 5 hu
    exact hm.cong (by rcases hc with h|h <;> simp [h,uncoded])

def slopeAt (Y : Config) (v : Tri) (i : Axis) : ℝ :=
  if liveSide Y v i then
    Moment.Rim.P (t Y (side v i)) (t Y (side v (i+1))) (t Y (side v (i+2))) else 0

namespace Local
variable {g : Chart} {r : Local} {k : Fin 4} {Y : Config} {p : Option Axis}

def pay (r : Local) (g : Chart) (Y : Config) :=
  ∑ i, (r.bill i).value g (side r.point i) Y

def rim (r : Local) (Y : Config) :=
  ∑ i, wage (r.coef i) * slopeAt Y r.point i

def total (r : Local) (g : Chart) (Y : Config) :=
  (r.routes.map fun u => source g (Y ∘ sample u.g) u.src).sum

theorem pay_at (hc : r.clean = true) (m : Mode Y r.point p) :
    At g.layout.p (vector g.word Y r.point)
      (trio fun i => (r.bill i).get g.degree (variableAt g.layout.p i) (decide (p = some i)))
      (r.pay g Y) := by
  have a (i : Axis) : At g.layout.p (vector g.word Y r.point)
      ((r.bill i).get g.degree (variableAt g.layout.p i) (decide (p = some i)))
      ((r.bill i).value g (side r.point i) Y) := by
    refine Bill.value_at _ _ _ _ _ (At.axis i) ?_
    rcases (Bool.or_eq_true _ _).mp hc with h|h
    · exact .inr ((m.active h i).trans ⟨decide_eq_true,of_decide_eq_true⟩)
    · exact .inl (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2 i).1
  rw [pay,Fin.sum_univ_three]
  exact ((a 0).plus (a 1)).plus (a 2)

theorem slope_at {P : CAP.Wsos.Params} {x : Vector3} {u v w : Entry} {a b c : ℝ}
    (hu : At P x u a) (hv : At P x v b) (hw : At P x w c) :
    At P x (slope u v w) (Moment.Rim.P a b c) :=
  have hd := ((At.one.plus hu).minus hv).minus hw
  ((hd.minus ((At.rat 3 4 (by decide)).times (hd.power 2))).plus
    ((At.rat 3 5 (by decide)).times ((hv.minus hw).power 2))).cong
    (by norm_num [Moment.Rim.P,Moment.Rim.gap])

theorem rim_at (hc : r.clean = true) (m : Mode Y r.point p) :
    At g.layout.p (vector g.word Y r.point) (r.faceCost g p) (r.rim Y) := by
  by_cases f : face r.point = true
  · have e := m.active f
    cases p with
    | none =>
      have h (i : Axis) : ¬liveSide Y r.point i := fun a => by cases (e i).mp a
      simp only [rim,slopeAt,if_neg (h _),mul_zero,sum_const_zero]
      exact At.zero
    | some i =>
      have H := r.product_at g Y
      have a (j : Axis) : liveSide Y r.point j ↔ i = j := (e j).trans ⟨Option.some.inj,congrArg some⟩
      rw [rim,sum_eq_single i]
      · rw [slopeAt,if_pos ((a i).mpr rfl)]
        exact (scaled_at _).times (slope_at (H i) (H (i+1)) (H (i+2)))
      · intro j _ ne
        rw [slopeAt,if_neg (fun x => ne ((a j).mp x).symm),mul_zero]
      · exact fun h => (h (mem_univ _)).elim
  · have hh := (Bool.or_eq_true _ _ |>.mp hc).resolve_left f
    have he (i : Axis) := (of_decide_eq_true (Bool.and_eq_true_iff.mp hh).2 i).2
    rw [m.valid.resolve_left f]
    simp only [rim,he,wage,Int.cast_zero,zero_div,zero_mul,sum_const_zero]
    exact At.zero

theorem checked (ok : validStore g.rows = true) (hw : g.word = word k) (h : Live k Y)
    (hr : r.accept g k = true) :
    wage r.due + 2 * r.total g Y + r.rim Y ≤ r.pay g Y := by
  obtain ⟨h₀,cut⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨h₁,full⟩ := Bool.and_eq_true_iff.mp h₀
  obtain ⟨clean,aligned⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨p,m⟩ := choose_mode h r.point (fun i => (validSide (g := g) aligned i).1)
  have pass : r.check g p = true := by
    cases p with
    | none => exact full
    | some i =>
      have hf := m.valid.resolve_right (Option.some_ne_none _)
      have he := WeakOrbit.eligible h ((m.active hf i).mpr rfl)
      exact of_decide_eq_true cut i (Bool.and_eq_true_iff.mpr ⟨hf,he⟩)
  have hx := cube aligned h hw
  obtain ⟨⟨u,hu,hu'⟩,⟨v,hv,hv'⟩⟩ := positive h m hx clean
  have root' : At g.layout.p (vector g.word Y r.point)
      (collect r.routes (r.root g)) (r.total g Y) :=
    collect_at _ (route_eval ok aligned Y)
  have he := (((((pay_at (g:=g) clean m).minus (At.two.times root')).minus hu).minus hv).minus
    (rim_at (g:=g) clean m))
  have hh := price_bound g.layout.valid hx he pass
  linarith only [hh,hu',hv']

end Local
end T22.WeakOrbit
