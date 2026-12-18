import T22.MomentOpposite

/-! Signed sums of the four-by-four cofactors on an insertion.
The vector of alternating three-by-three minors represents the
dependence. We prove its signs directly from the four rim bands
and the supporting plane, without an extra mesh enumeration. -/
noncomputable section
namespace T22.Moment.Rim
open Census FaceDraw Strong Rank.Labels
open scoped RealInnerProductSpace

def minors (a b c d : V) : Fin 4 → ℝ :=
  ![-vol d b c,-vol d c a,-vol d a b,vol a b c]

def adj (a b c d : V) (i j : Fin 4) : ℝ :=
  minors a b c d i * minors a b c d j

def signed (a b c d : V) (i : Fin 4) :=
  (if i < 2 then (-1:ℝ) else 1) * ∑ j, adj a b c d i j

variable {a b c d n : V} {r s t H : ℝ}

theorem minor_values (e : d = r • a + s • b + t • c) :
    minors a b c d = (fun i => (![-r,-s,-t,1] : Fin 4 → ℝ) i * vol a b c) := by
  funext i
  fin_cases i <;> simp [minors,e,vol] <;> ring

theorem radial {x u v y z : ℝ} (hx : x ∈ Set.Icc (0.334978:ℝ) 0.475)
    (hc : u ∈ Set.Icc (0.515:ℝ) 0.795) (hc' : v ∈ Set.Icc (0.515:ℝ) 0.795)
    (hd : y ∈ Set.Icc (0.515:ℝ) 0.795) (hd' : z ∈ Set.Icc (0.515:ℝ) 0.795)
    (ea : y = r + s*x + t*u) (eb : z = r*x + s + t*v) (ht : t < 0) : 0 ≤ r :=
  have h1 : 0 < 1-x^2 := by nlinarith only [hx.1,hx.2]
  have h2 : 0 ≤ u-x*v :=
    by linarith only [hc.1,mul_le_mul hx.2 hc'.2 (by linarith only [hc'.1]) (by norm_num)]
  have h3 : 0 ≤ y-x*z :=
    by linarith only [hd.1,mul_le_mul hx.2 hd'.2 (by linarith only [hd'.1]) (by norm_num)]
  nonneg_of_mul_nonneg_left
    (by linarith only [ea,congrArg (x*·) eb,h3,mul_nonpos_of_nonpos_of_nonneg ht.le h2] :
      0 ≤ r*(1-x^2)) h1

theorem signed_nonneg {x : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ac : Data ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫) (ad : Data ⟪a,b⟫ ⟪a,d⟫ ⟪b,d⟫)
    (op : vol a b c * vol a b d < 0)
    (hp : 0 < H) (q₁ : ⟪x,a⟫ = H) (q₂ : ⟪x,b⟫ = H) (q₃ : ⟪x,c⟫ = H)
    (q₄ : ⟪x,d⟫ ≤ H) (i : Fin 4) : 0 ≤ signed a b c d i :=
  have nz := left_ne_zero_of_mul op.ne
  let ⟨r,s,t,e⟩ := FaceDraw.span nz d
  have ev : vol a b d = t * vol a b c := by rw [e]; simp [vol]; ring
  have ht : t < 0 :=
    neg_of_mul_neg_left (by linarith only [op,congrArg (vol a b c * ·) ev]) (sq_nonneg (vol a b c))
  have ea : ⟪a,d⟫ = r + s*⟪a,b⟫ + t*⟪a,c⟫ := by
    rw [e];simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,one_pow,mul_one]
  have eb : ⟪b,d⟫ = r*⟪a,b⟫ + s + t*⟪b,c⟫ := by
    rw [e];simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one,real_inner_comm a b]
  have hr := radial ac.ab ac.ac ac.bc ad.ac ad.bc ea eb ht
  have hs := radial ac.ab ac.bc ac.ac ad.bc ad.ac
    (show ⟪b,d⟫ = s+r*⟪a,b⟫+t*⟪b,c⟫ by rw [eb,add_comm s])
    (show ⟪a,d⟫ = s*⟪a,b⟫+r+t*⟪a,c⟫ by rw [ea,add_comm r]) ht
  have hh : 0 ≤ 1-r-s-t :=
    have h := q₄
    by rw [e,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,q₁,q₂,q₃] at h
       exact nonneg_of_mul_nonneg_left (by linarith only [h] : 0 ≤ (1-r-s-t)*H) hp
  have nz' := mul_nonneg hh (sq_nonneg (vol a b c))
  by
    fin_cases i <;> simp [signed,adj,minor_values e,Fin.sum_univ_succ]
    all_goals linarith only [nz',mul_nonneg hr nz',mul_nonneg hs nz',mul_nonneg (neg_nonneg.mpr ht.le) nz']

theorem row_sign {Y : Config} {q : ℕ} {i j k l : Vertex}
    (s : State Y q) (hg : Drawing.Gaps Y) (f : Price.Fan Y q)
    (h : face q i j k = true) (h' : face q i j l = true) (ne : k ≠ l)
    (weak : ⟪Y i,Y j⟫ < 0.475) (p : Fin 4) :
    0 ≤ signed (Y i) (Y j) (Y k) (Y l) p :=
  let ⟨⟨ij,ik⟩,jk⟩ := show (edge q i j = true ∧ edge q i k = true) ∧ edge q j k = true
    from by simpa only [face,Bool.and_eq_true] using h
  let ⟨⟨_,il⟩,jl⟩ := show (edge q i j = true ∧ edge q i l = true) ∧ edge q j l = true
    from by simpa only [face,Bool.and_eq_true] using h'
  let ⟨v,w,_,hw,hi,hj,hk,le⟩ := s.height _ _ _ ij ik jk
  have hu := s.minimal.1.2
  signed_nonneg (hu i) (hu j) (side s hg h weak) (side s hg h' weak)
    (f.opposite h h' ne) ((by norm_num : (0:ℝ)<0.817).trans hw) hi hj hk (le weak _ il jl) p

end T22.Moment.Rim
