import T22.RankMarkedScan

/-! A vertex contributes no angular root on a triple if one of
the other vertices carries the zero feature at that root. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Factory CAP.ThreePoint Unordered Finset
open CAP.Enum Moment.MarkCharge
open scoped RealInnerProductSpace

theorem signed_zero (w d : ℕ) : signed w 0 d = 0 := by
  have h : CAP.slot w 0 d = 0 := by simp [CAP.slot]
  simp only [signed,h,show Nat.land (2^(w-1)-1) 0 = 0 from Nat.and_zero _,Nat.cast_zero,neg_zero,ite_self]

theorem vertex_zero (x y z : ℝ) : val3 0 x y z = 0 := by
  simp [val3,signed_zero]

variable {g : Marked} {b : Bank} {i j k : Label}

theorem feat_zero (hb : g.empty = true) (hv : g.nullIndex i j = true)
    (p : Fin g.orders) (r : Fin 106) : g.feat i j p.val r = 0 := by
  have h := (allBelow_iff _ _).mp hv _ p.isLt
  have he : Seal.entry (load g.rows 0) r.val = 0 :=
    eq_of_beq ((allBelow_iff _ _).mp hb _ r.isLt)
  unfold feat
  apply sum_eq_zero
  intro d hd
  have hk : g.index i j p.val d = 0 :=
    Nat.beq_eq.mp ((allBelow_iff _ _).mp h d (mem_range.mp hd))
  simp [y,hk,he]

theorem root_zero (hb : g.empty = true) (h : g.nullAt i j k = true) (Y : Config) :
    g.forms.roots Y i j k = 0 := by
  have hz (u v w : Poly) : g.forms.rootPoly i j k u v w = 0 := by
    simp only [Data.rootPoly,forms,root]
    apply sum_eq_zero
    intro p _
    rcases Bool.or_eq_true_iff.mp h with a|a
    · simp [feat_zero hb a p,plug]
    · simp [feat_zero hb a p,plug]
  have ev := g.forms.eval_rootPoly Y (0 : Vector3) i j k
    (MvPolynomial.eval_C _) (MvPolynomial.eval_C _) (MvPolynomial.eval_C _)
  rw [hz,map_zero] at ev
  exact ev.symm

theorem share_vanish (h : g.shareWord i j k = 0) (Y : Config) :
    g.forms.shares Y i j k = 0 := by
  simp [Data.shares,forms,share,h,signed_zero]

theorem inactive {i j k : Label} (hw : wzero b i j k = true) (p : Fin 3) :
    weakAdjust b i j k p = 0 :=
  let ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hw
  let ⟨h₃,h₄⟩ := Bool.and_eq_true_iff.mp h₂
  by
    fin_cases p
    · exact Nat.beq_eq.mp h₁
    · exact Nat.beq_eq.mp h₃
    · exact Nat.beq_eq.mp h₄

theorem ordinary_transfer (hw : wzero b i j k = true) (ij : i < j) (jk : j < k)
    (w : ℕ) (Y : Config) :
    Q b w Y i j k = MvPolynomial.eval (triple w Y i j k) (poly3 (adjust b i j k)) := by
  classical
  simp only [Q,if_pos (And.intro ij jk),inactive hw,vertex_zero,ite_self,sum_const_zero,add_zero,eval3]
  rfl

theorem free_bound (hb : g.empty = true) (hw : wzero b i j k = true) (hf : g.free b i j k = true)
    (ij : i < j) (jk : j < k) (Y : Config) :
    g.credit i j k ≤ tri (g.forms.roots Y) (g.forms.shares Y) i j k +
       Q b g.word Y i j k := by
  simp only [free,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hf
  obtain ⟨h0,ht,a1,a2,a3,r1,r2,r3⟩ := hf
  rw [ordinary_transfer hw ij jk,eval3,h0,vertex_zero,tri,
    root_zero hb r1,root_zero hb r2,root_zero hb r3,share_vanish a1,
    share_vanish a2,share_vanish a3]
  have hd : (g.led.net i.val j.val k.val:ℝ) ≤ 2^127 := by exact_mod_cast ht
  unfold credit Ledger.rawTriple
  linarith

end T22.Labelled.Seal.Marked
