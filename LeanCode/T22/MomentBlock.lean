import T22.MomentGram
import T22.MomentLedger
import T22.Minimizer

/-! Contract the integral factors against position, compound, zonal,
traceless, projection and tangent-frame matrices. The same label may
occur more than once with different polynomial features. -/
noncomputable section
namespace T22.Moment
open Finset CAP.Wsos
open scoped RealInnerProductSpace

inductive Kernel (n : ℕ)
  | scalar
  | position (i : Fin n → Vertex)
  | compound (i j : Fin n → Vertex)
  | traceless (i j : Fin n → Vertex)
  | along (v : Vertex) (i : Fin n → Vertex)
  | normal (v : Vertex) (i : Fin n → Vertex)
  | zonal (k : ℕ) (i : Fin n → Vertex)
  | rooted (v : Vertex) (k : ℕ) (i : Fin n → Vertex)

def Kernel.value {n : ℕ} (Y : Config) : Kernel n → Fin n → Fin n → ℝ
  | .scalar => fun _ _ => 1
  | .position a => fun i j => ⟪Y (a i),Y (a j)⟫
  | .compound a b => fun i j =>
      ⟪Y (a i),Y (a j)⟫*⟪Y (b i),Y (b j)⟫ - ⟪Y (a i),Y (b j)⟫*⟪Y (b i),Y (a j)⟫
  | .traceless a b => fun i j =>
      (⟪Y (a i),Y (a j)⟫*⟪Y (b i),Y (b j)⟫ + ⟪Y (a i),Y (b j)⟫*⟪Y (b i),Y (a j)⟫)/2 -
        ⟪Y (a i),Y (b i)⟫*⟪Y (a j),Y (b j)⟫/3
  | .along v a => fun i j => ⟪Y v,Y (a i)⟫ * ⟪Y v,Y (a j)⟫
  | .normal v a => fun i j => ⟪Y (a i),Y (a j)⟫ - ⟪Y v,Y (a i)⟫ * ⟪Y v,Y (a j)⟫
  | .zonal k a => fun i j => Rank.Zonal.P k ⟪Y (a i),Y (a j)⟫
  | .rooted v k a => fun i j =>
      Rank.Zonal.Q k ⟪Y v,Y (a i)⟫ ⟪Y v,Y (a j)⟫ ⟪Y (a i),Y (a j)⟫

theorem Kernel.positive {n : ℕ} {Y : Config} (ha : admissible Y) :
    ∀ K : Kernel n, Positive (K.value Y)
  | .scalar => by simpa only [value,mul_one] using positive_scalar (fun _ : Fin n => (1:ℝ))
  | .position a => positive_position (Y ∘ a)
  | .compound a b => positive_compound (Y ∘ a) (Y ∘ b)
  | .traceless a b => positive_traceless (Y ∘ a) (Y ∘ b)
  | .along v a => positive_scalar (fun i => ⟪Y v,Y (a i)⟫)
  | .normal v a => positive_projection (ha.2 v) (Y ∘ a)
  | .zonal k a => positive_zonal (Y ∘ a) (fun i => ha.2 (a i)) k
  | .rooted v k a => positive_root ha v k a

structure Block where
  n : ℕ
  rank : ℕ
  bits : ℕ
  k : Kernel n
  factor : Fin n → Fin rank → ℤ
  feature : Config → Fin n → ℝ
  weight : Config → ℝ

def Block.charge (a : Block) (Y : Config) :=
  a.weight Y * (∑ i, ∑ j, (∑ l, (a.factor i l : ℝ) * (a.factor j l : ℝ)) *
    (a.feature Y i * a.feature Y j * a.k.value Y i j)) / 2^(2*a.bits)

theorem Block.nonneg (a : Block) {Y : Config}
    (ha : admissible Y) (hw : 0 ≤ a.weight Y) : 0 ≤ a.charge Y :=
  let K := fun i j => a.feature Y i * a.feature Y j * a.k.value Y i j
  have pos : Positive K := positive_scale (a.k.positive ha) (a.feature Y)
  have h : 0 ≤ ∑ l, ∑ i, ∑ j, (a.factor i l : ℝ) * (a.factor j l : ℝ) * K i j :=
    sum_nonneg fun l _ => pos (fun i => (a.factor i l : ℝ))
  have e : 0 ≤ ∑ i, ∑ j, (∑ l, (a.factor i l : ℝ) * (a.factor j l : ℝ)) * K i j :=
    by
      simp only [sum_mul]
      exact h.trans_eq (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm))
  div_nonneg (mul_nonneg hw e) (by positivity)

def charge (B : List Block) (Y : Config) := (B.map (fun b => b.charge Y)).sum

theorem charge_nonneg (B : List Block) {Y : Config}
    (ha : admissible Y) (hw : ∀ b ∈ B, 0 ≤ b.weight Y) : 0 ≤ charge B Y :=
  List.sum_nonneg fun _ hx =>
    let ⟨b,hb,e⟩ := List.mem_map.mp hx
    (b.nonneg ha (hw b hb)).trans_eq e

/-- Moment variables can use different domains on different events.
The mixed slots in the double-insertion projection are products of
degree-one entries on the trivial interval [-1,1]. -/
structure Coordinate where
  i : Vertex
  j : Vertex
  axis : Option Box
  power : ℕ

def Coordinate.eval (c : Coordinate) (Y : Config) :=
  tV (c.axis.elim ⟪Y c.i,Y c.j⟫ (fun b => b.norm ⟪Y c.i,Y c.j⟫)) c.power

def Coordinate.Fits (c : Coordinate) (Y : Config) :=
  c.axis.elim (|⟪Y c.i,Y c.j⟫| ≤ 1) (fun b => ⟪Y c.i,Y c.j⟫ ∈ Set.Icc b.lo b.hi)

theorem Coordinate.bound (c : Coordinate) {Y : Config} (hc : c.Fits Y) :
    |c.eval Y| ≤ 1 :=
  have h : |c.axis.elim ⟪Y c.i,Y c.j⟫ (fun b => b.norm ⟪Y c.i,Y c.j⟫)| ≤ 1 :=
    match e : c.axis with
    | none => by simpa only [Fits,e,Option.elim] using hc
    | some b => b.norm_le (by simpa only [Fits,e,Option.elim] using hc)
  abs_tV_le h c.power

def tensor (axes : List Coordinate) (Y : Config) :=
  (axes.map (fun c => c.eval Y)).prod

theorem tensor_abs (Y : Config) : ∀ axes : List Coordinate,
    (∀ a ∈ axes, a.Fits Y) → |tensor axes Y| ≤ 1
  | [], _ => by simp [tensor]
  | a::as, h =>
    have ha := a.bound (h a List.mem_cons_self)
    have hb := tensor_abs Y as fun b hb => h b (List.mem_cons_of_mem _ hb)
    have hc : |a.eval Y| * |tensor as Y| ≤ 1 := (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
    by simpa only [tensor,List.map_cons,List.prod_cons,abs_mul] using hc

structure Term where
  event : Config → Bool
  axes : List Coordinate

def Term.eval (a : Term) (Y : Config) : ℝ :=
  if a.event Y then tensor a.axes Y else 0

theorem Term.bound (a : Term) (Y : Config)
    (h : a.event Y → ∀ c ∈ a.axes, c.Fits Y) : |a.eval Y| ≤ 1 :=
  if e : a.event Y then by simpa [eval,e] using tensor_abs Y a.axes (h e)
  else by simp [eval,e]

end T22.Moment
