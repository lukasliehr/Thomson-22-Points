import T22.FaceHeight
import T22.FaceAngles

/-!
# Local geometric inputs for a spherical embedding

The only angles used below are those of the original rotation, and
the only paths tested are paths from an interior normal through a side.
A trapped particle witnesses the small side of a nonfacial three-cycle.
-/
noncomputable section
open Finset T22.DrawingCounts
open scoped RealInnerProductSpace
namespace T22.Drawing

structure Cell (Y : Config) (S : Finset Label) (i j k : Label) where
  u : Center (Y i) (Y j) (Y k)
  side (x y z : ℝ) : 0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = 1 →
    u.d • u.n = x • Y i + y • Y j + z • Y k → Boundary Y S u.n

variable {Y : Config} {S : Finset Label} {i j k l : Label}

theorem Cell.inside (r : Cell Y S i j k) (ha : admissible Y) (g : Gaps Y) (c : Cover Y)
    (h : ∀ z ∈ S, ⟪r.u.n,Y z⟫ ≤ r.u.d) : r.u.Inside :=
  fun x y z hx hy hz he hr =>
    have ⟨p,hp,hi⟩ := transfer ha g c r.u.unit (r.side x y z hx hy hz he hr)
    hi.trans_le (h p hp)

theorem triangle_height (ha : admissible Y) (g : Gaps Y) (c : Cover Y)
    (regions : ∀ i j k, Adj Y i j → Adj Y i k → Adj Y j k →
      Nonempty (Cell Y {i,j,k} i j k)) : TrianglesHigh Y :=
  fun i j k ij ik jk =>
    have ⟨r⟩ := regions i j k ij ik jk
    have ab := mem_neighbors.mp ij
    have ac := mem_neighbors.mp ik
    have bc := mem_neighbors.mp jk
    have h₁ := (g.cap _ _ ab.1.symm).le
    have h₂ := (g.cap _ _ ac.1.symm).le
    have h₃ := (g.cap _ _ bc.1.symm).le
    have hh : ∀ z ∈ ({i,j,k} : Finset Label), ⟪r.u.n,Y z⟫ ≤ r.u.d :=
      fun _ e => (mem_insert.mp e).elim (fun t => t.symm ▸ r.u.ha.le)
        fun e' => (mem_insert.mp e').elim (fun t => t.symm ▸ r.u.hb.le)
           (fun t => (mem_singleton.mp t).symm ▸ r.u.hc.le)
    ⟨r.u.n,r.u.d,r.u.unit,r.u.height (ha.2 i) (ha.2 j) (ha.2 k) h₁ h₂ h₃ ac.2 bc.2
      (r.u.contact (ha.2 i) (ha.2 j) (ha.2 k) ab.2 h₂ h₃) (r.inside ha g c hh),
      r.u.ha,r.u.hb,r.u.hc⟩

structure QuadChoice (Y : Config) (i j k l : Label) where
  ik : Adj Y i k
  jk : Adj Y j k
  il : Adj Y i l
  jl : Adj Y j l
  chord : Center.Outer (Y i) (Y j) (Y k) (Y l)
  front : Cell Y {i,j,k,l} i j k
  back : Cell Y {i,j,k,l} i j l

end T22.Drawing
