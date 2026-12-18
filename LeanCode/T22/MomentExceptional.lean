import T22.MomentWeight

/-! The solid qx requires no additional interval, orientation or block
positivity assumptions. The remaining coefficient identity is a
polynomial calculation, and the two univariate-sign choices for the
angle are shared with all other comparison inputs. -/
noncomputable section
namespace T22.Moment.Solid
open Census

structure Factor where
  n : ℕ
  rank : ℕ
  kernel : Kernel n
  raw : Fin n → Fin rank → ℤ
  feature : Config → Fin n → ℝ
  weight : Weight

def Factor.block (a : Factor) : Block :=
  ⟨a.n,a.rank,26,a.kernel,a.raw,a.feature,fun Y => a.weight.value Y⟩

structure RowData where
  factors : List Factor
  axes : ℕ → List Axis
  constant : ℝ
  residual : ℕ → ℝ

def RowData.data (a : RowData) : Data where
  blocks := a.factors.map Factor.block
  terms i := ⟨fun _ => true, (a.axes i).map Axis.coord⟩
  constant := a.constant
  residual := a.residual

theorem RowData.fits (a : RowData) {Y : Config} (h : Setup Y) (i : ℕ)
    (c : Coordinate) (hc : c ∈ (a.data.terms i).axes) : c.Fits Y :=
  let ⟨v,_,e⟩ := List.mem_map.mp hc
  e ▸ v.fits h

theorem RowData.nonneg (a : RowData) {Y : Config} (h : Setup Y)
    (hp : ∀ p, Theta.Interior p) (B : Block) (hb : B ∈ a.data.blocks) :
    0 ≤ B.weight Y :=
  let ⟨v,_,e⟩ := List.mem_map.mp hb
  e ▸ v.weight.nonneg h hp

def PolynomialIdentity : Prop :=
  ∃ a : RowData, Valid receipt (sheet a.data) ∧
    ∀ Y : Config, admissible Y → cost a.data Y =
      a.constant + dot a.residual ((sheet a.data).moment Y) 1 receipt.parts

def Reduced : Prop := (∀ p, Theta.Interior p) ∧ PolynomialIdentity

theorem exceptional (h : Reduced) (Y : Config) (hs : State Y (strong.row 2))
    (hb : Price.Compatible Y (strong.row 2)) (hf : Full Y (strong.row 2))
    (_hn : Packed.Bern.Nonedges Y (strong.row 2)) (ha : Strong.Angles (strong.row 2) Y)
    (hv : Drawing.Numerical Y) : 185.28753615 < energy Y :=
  let ⟨hp,a,hv₁,he⟩ := h
  have eq : strong.row 2 = g := same
  have hq : Full Y g := eq ▸ hf
  have st : State Y g := eq ▸ hs
  have ar : Strong.Angles g Y := eq ▸ ha
  have ht := setup st hq hb.gaps hv.crossing ar
  have id : Identity a.data Y :=
    ⟨fun i k _ => a.fits (ht k) i, fun k => a.nonneg (ht k) hp, he Y hs.minimal.1⟩
  comparison verify hv₁ hs.minimal.1 (full_marks hq) (model st hb.gaps hq id)

end T22.Moment.Solid
