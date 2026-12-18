import T22.FaceEncoding
import T22.FaceTriangle

/-! A16. Complete along a sequence of choices with supporting-plane witnesses. -/
noncomputable section
open Finset T22.DrawingCounts
open scoped Classical RealInnerProductSpace
namespace T22.Drawing

/-- A unit normal whose two specified vertices have height above the threshold. -/
def High (x y : V) := ∃ z : V, ‖z‖ = 1 ∧ 0.817 < ⟪z,x⟫ ∧ 0.817 < ⟪z,y⟫

theorem High.swap {x y : V} (h : High x y) : High y x :=
  have ⟨n,hn,hx,hy⟩ := h
  ⟨n,hn,hy,hx⟩

theorem High.floor {x y : V} (h : High x y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    0.334978 ≤ ⟪x,y⟫ :=
  have ⟨n,hn,h₁,h₂⟩ := h
  have h₃ : 2*0.817 < ‖x+y‖ :=
    have h₄ := real_inner_le_norm n (x+y)
    by linarith only [h₁,h₂,show ⟪n,x+y⟫ = ⟪n,x⟫+⟪n,y⟫ from inner_add_right _ _ _, h₄.trans_eq (show ‖n‖*‖x+y‖ = ‖x+y‖ by rw [hn,one_mul])]
  have h₅ := pow_le_pow_left₀ (by norm_num) h₃.le 2
  by linarith only [h₅,norm_add_sq_real x y,congrArg (·^2) hx,congrArg (·^2) hy]

/-- Supporting equation of one facet at one diagonal, with the opposite
corner on the closed inner side. -/
def Plane (Y : Config) (i j k z : Label) : Prop :=
  ∃ (v : V) (d : ℝ), ‖v‖ = 1 ∧ 0.817 < d ∧ ⟪v,Y i⟫ = d ∧ ⟪v,Y j⟫ = d ∧
    ⟪v,Y k⟫ = d ∧ ⟪v,Y z⟫ ≤ d

def DiagData (Y : Config) (i j : Label) : Prop :=
  ∃ u v, u ≠ v ∧ Adj Y i u ∧ Adj Y j u ∧ Adj Y i v ∧ Adj Y j v ∧
    Plane Y i j u v ∧ Plane Y i j v u

theorem Plane.swap {Y : Config} {i j k z} (h : Plane Y i j k z) : Plane Y j i k z :=
  have ⟨n,d,hn,hd,hi,hj,hk,hz⟩ := h
  ⟨n,d,hn,hd,hj,hi,hk,hz⟩

theorem DiagData.swap {Y : Config} {i j} (h : DiagData Y i j) : DiagData Y j i :=
  have ⟨u,v,ne,a,b,c,e,f,g⟩ := h
  ⟨u,v,ne,b,a,e,c,f.swap,g.swap⟩

theorem DiagData.high {Y : Config} {i j} (h : DiagData Y i j) : High (Y i) (Y j) :=
  have ⟨_,_,_,_,_,_,_,f,_⟩ := h
  have ⟨n,_,hn,hd,hi,hj,_,_⟩ := f
  ⟨n,hn,hd.trans_eq hi.symm,hd.trans_eq hj.symm⟩

/-- Supporting heights already established on all added edges. -/
def Supported (Y : Config) (A : Atlas) :=
  ∀ i j, A.edge i j → Adj Y i j ∨ DiagData Y i j

/-- Local geometric obligation on a pending quadrilateral. -/
def Resolve (Y : Config) (A : Atlas) :=
  ∀ (B : Atlas) (n : ℕ), B.Reverse A n → B.Sphere → Supported Y B →
    B.pending.Nonempty → ∃ x u y v, B.Cut x u y v ∧ DiagData Y x y

variable {Y : Config} {A B T : Atlas} {n m : ℕ}

theorem Atlas.Reverse.trans (p : T.Reverse B m) (q : B.Reverse A n) :
    T.Reverse A (m+n) := by
  induction q with
  | start => exact p
  | erase c can _ ih => exact .erase c can ih

theorem Supported.split {x u y v : Label} (s : Supported Y A) (hh : DiagData Y x y) :
    Supported Y (A.split x u y v) :=
  fun i j e => e.elim (s i j) fun eq => Or.inr (eq.elim
    (fun p => p.1.symm ▸ p.2.symm ▸ hh)
    (fun p => p.1.symm ▸ p.2.symm ▸ hh.swap))

theorem Resolve.complete {B : Atlas} {n : ℕ} (hs : B.Sphere) (r : Resolve Y A)
    (p : B.Reverse A n) (s : Supported Y B) :
    ∃ T k, T.Sphere ∧ T.Pure ∧ B.pending.card = 4*k ∧ T.Reverse B k ∧ Supported Y T := by
  by_cases he : B.pending = ∅
  · refine ⟨B,0,hs,?_,by simp [he],.start,s⟩
    intro x u e
    exact (hs.short x u e).resolve_right (fun q => by
      have := Atlas.mem_pending.mpr q
      simp [he] at this)
  obtain ⟨x,u,y,v,c,hh⟩ := r B n p hs s (nonempty_iff_ne_empty.mpr he)
  have hd : (B.split x u y v).pending.card < B.pending.card := by
    have := c.pending_card
    omega
  have path : (B.split x u y v).Reverse B 1 := .erase c c.can_delete .start
  obtain ⟨T,k,hT,pT,e,t,st⟩ := Resolve.complete c.sphere_split r (path.trans p) (s.split hh)
  exact ⟨T,k+1,hT,pT,by have := c.pending_card; omega,.erase c c.can_delete t,st⟩
termination_by B.pending.card

theorem Supported.floor (s : Supported Y T) (ha : admissible Y) (i j) (e : T.edge i j) :
    0.334978 ≤ ⟪Y i,Y j⟫ :=
  (s i j e).elim
    (fun adj => le_trans (by norm_num : (0.334978:ℝ) ≤ 0.475) (mem_neighbors.mp adj).2)
    (fun h => h.high.floor (ha.2 i) (ha.2 j))

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]
    {M : Map E F}

theorem Contacts.supported_completion (h : Contacts Y M) (hd : Degrees Y) (K : Fan M)
    (hr : Reduced (stats h hd K)) (fac : Facial Y M) (r : Resolve Y h.atlas) :
    ∃ T d, Completed h T d ∧ Supported Y T :=
  have s : Supported Y h.atlas := fun _ _ e => Or.inl e
  have ⟨T,d,hs,ht,eh,path,st⟩ :=
    Resolve.complete (h.sphere hd K hr fac) r (.start (T := h.atlas)) s
  have hn : 54 ≤ Fintype.card E := hr.minEdges
  have hq := quad_count h hd K hr
  have hc := h.pending_count hd K hr fac
  ⟨T,d,⟨hs,ht,by omega,by omega,path,h.root_degree_sum hd K hr fac path ht hs⟩,st⟩

end T22.Drawing
