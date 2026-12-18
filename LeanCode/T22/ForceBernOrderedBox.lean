import T22.ForceBernOrder
import T22.ForceBernBox

/-! Ordered cells on the unit cube and their images in three product intervals. -/
namespace T22.ForceBern
open CAP CAP.Bernstein

def OrderSign (s : Bool) (P : Params) (X Y : ℕ) : Prop :=
  ∀ x y z : ℝ, (0 ≤ x ∧ x ≤ 1) → (0 ≤ y ∧ y ≤ 1) → (0 ≤ z ∧ z ≤ 1) →
    x ≤ y → (s = true → y ≤ z) → pEval P Y x y z ≤ 0 → 0 ≤ pEval P X x y z

def UnitCube (P : Params) := P.c1 = 0 ∧ P.c2 = 0 ∧ P.c3 = 0 ∧
  P.w1 = 1 ∧ P.w2 = 1 ∧ P.w3 = 1 ∧ P.q1 = 1 ∧ P.q2 = 1 ∧ P.q3 = 1 ∧
  P.o1 = 0 ∧ P.o2 = 0 ∧ P.o3 = 0

instance (P : Params) : Decidable (UnitCube P) := by unfold UnitCube; infer_instance

theorem order_root {s P X Y C a b} (hc : UnitCube P) (cap : Capacity P C)
    (hx : rootOk P X = true) (hy : rootOk P Y = true)
    (hl : dominates P C (rootX P X) a = true) (hr : dominates P C (rootX P Y) b = true)
    (h : OrderedSafe s whole (slim P C) a b) : OrderSign s P X Y :=
  fun x y z h1 h2 h3 h₁ h₂ hd =>
  let w := fun i : ℕ => if i = 0 then x else if i = 1 then y else z
  let u := fun i => 1 - w i
  have hv : ∀ i, 0 ≤ w i := fun i => by simp only [w]; split_ifs <;> linarith [h1.1,h2.1,h3.1]
  have hu : ∀ i, 0 ≤ u i := fun i => by simp only [u,w]; split_ifs <;> linarith [h1.2,h2.2,h3.2]
  have hi : Inside whole w u w := fun i => by norm_num [Sides.contains,whole,u]
  have ho : Sorted s w := ⟨h₁,h₂⟩
  have hp := (rootOk_eq P X hx).1
  let ⟨a1,a2,a3,b1,b2,b3,c1,c2,c3,d1,d2,d3⟩ := hc
  have e1 : P.q1*x = P.c1 + P.w1*x - P.o1 := by simp [a1,b1,c1,d1]
  have e2 : P.q2*y = P.c2 + P.w2*y - P.o2 := by simp [a2,b2,c2,d2]
  have e3 : P.q3*z = P.c3 + P.w3*z - P.o3 := by simp [a3,b3,c3,d3]
  le_of_not_gt fun he => h w u w ho hi hu hv
    (bad_slim hp cap hl hu hv (root_bad P X hx x y z x y z e1 e2 e3 true he.le (fun _ => he)))
    (bad_slim hp cap hr hu hv (root_bad P Y hy x y z x y z e1 e2 e3 false hd (fun e => by contradiction)))

theorem OrderSign.on_box {s : Bool} {P : Params} {X Y d : ℕ} {a b c : Span}
    (hs : OrderSign s P X Y) (hc : ConeOK P Y d a b c)
    {u v t : ℝ} (hi : a.contains u) (hj : b.contains v) (hk : c.contains t)
    (h₁ : a.coord u ≤ b.coord v) (h₂ : s = true → b.coord v ≤ c.coord t)
    (hd : 0 ≤ det u v t) :
    0 ≤ pEval P X (a.coord u) (b.coord v) (c.coord t) :=
  let ⟨hdata,wa,wb,wc,h⟩ := hc
  let ⟨hx,ex⟩ := Span.param wa hi
  let ⟨hy,ey⟩ := Span.param wb hj
  let ⟨hz,ez⟩ := Span.param wc hk
  hs _ _ _ hx hy hz h₁ h₂ (negDet_le hdata h (by rw [ex,ey,ez]; exact hd))

end T22.ForceBern
