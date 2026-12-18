import T22.PriceTrig

/-! The support inequality on the other corner gives a sum of the two
signed half-angle tangents. This avoids comparing spherical areas. -/
noncomputable section
namespace T22.Price.Chart
open Real Finset FaceDraw Rank.Labels Strong
open scoped RealInnerProductSpace

def excess (a b c : V) := turn ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫

def gap (a b c : V) := 1+⟪a,b⟫-⟪a,c⟫-⟪b,c⟫

theorem delta_pos {a b c : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    |vol a b c|^2 = delta ⟪a,b⟫ ⟪a,c⟫ ⟪b,c⟫ := by
  rw [sq_abs,detGram]
  simp only [real_inner_self_eq_norm_sq,ha,hb,hc,delta]
  ring

theorem slope {a b c d n : V} {r : ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hpos : 0 < 1+⟪a,b⟫) (h : vol a b c * vol a b d < 0)
    (hr : 0 < r) (nae : ⟪n,a⟫ = r) (nbe : ⟪n,b⟫ = r) (nce : ⟪n,c⟫ = r)
    (nd : ⟪n,d⟫ ≤ r) :
    0 ≤ gap a b c / |vol a b c| + gap a b d / |vol a b d| :=
  have en := left_ne_zero_of_mul h.ne
  let ⟨x,y,z,e⟩ := FaceDraw.span en d
  have ev : vol a b d = z * vol a b c := by rw [e]; simp [vol]; ring
  have hz : z < 0 :=
    neg_of_mul_neg_left (by linarith only [h,congrArg (vol a b c * ·) ev]) (sq_nonneg (vol a b c))
  have ez : |vol a b d| = -z*|vol a b c| :=
    by rw [ev,abs_mul,abs_of_neg hz]
  have es : x+y+z ≤ 1 :=
    have ne := nd
    by rw [e,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
       real_inner_smul_right,nae,nbe,nce] at ne
       exact le_of_mul_le_mul_right (by linarith only [ne]) hr
  have cross : 0 ≤ -z * gap a b c + gap a b d :=
    have hp := mul_nonneg hpos.le (sub_nonneg.mpr es)
    by
      rw [e]
      simp only [gap,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,hb,
        real_inner_comm a b]
      linarith only [hp]
  have hv := abs_pos.mpr en
  have hv' := mul_pos (neg_pos.mpr hz) hv
  by
    rw [ez]
    exact (div_nonneg cross hv'.le).trans_eq (by rw [add_div,mul_div_mul_left _ _ (neg_pos.mpr hz).ne'])


variable {Y : Config} {q : ℕ} {i j k l : Vertex}

theorem tangents (s : Census.State Y q) (hf : Fan Y q) (h : face q i j k = true) :
    -(π/2) < excess (Y i) (Y j) (Y k)/2 ∧
      tan (excess (Y i) (Y j) (Y k)/2) = gap (Y i) (Y j) (Y k) / |vol (Y i) (Y j) (Y k)| :=
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  have u := s.minimal.1.2
  tangent (Fan.clip s c) (Fan.clip s d) (Fan.clip s b)
    (abs_pos.mpr (hf.proper h)) (delta_pos (u i) (u j) (u k))

theorem side_sum (s : Census.State Y q) (hf : Fan Y q)
    (h : face q i j k = true) (h' : face q i j l = true)
    (hn : k ≠ l) (hw : ⟪Y i,Y j⟫ < 0.475) :
    0 ≤ excess (Y i) (Y j) (Y k) + excess (Y i) (Y j) (Y l) :=
  let ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  let ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  let ⟨a',b'⟩ := Bool.and_eq_true_iff.mp h'
  let ⟨_,d'⟩ := Bool.and_eq_true_iff.mp a'
  let ⟨_,_,_,ht,ha,hb,hc,hd⟩ := s.height i j k c d b
  have e := slope (s.minimal.1.2 i) (s.minimal.1.2 j)
    (by linarith only [s.edgeLo i j c]) (hf.opposite h h' hn)
      ((by norm_num : (0:ℝ) < 0.817).trans ht) ha hb hc (hd hw l d' b')
  let ⟨p,u⟩ := tangents s hf h
  let ⟨r,v⟩ := tangents s hf h'
  combine p r ((congrArg₂ (· + ·) u v).symm ▸ e)


theorem delaunay (s : Census.State Y q) (hf : Fan Y q)
    (ij : edge q i j = true) (hw : ⟪Y i,Y j⟫ < 0.475) :
    0 ≤ ∑ k, if face q i j k then excess (Y i) (Y j) (Y k) else 0 :=
  let ⟨a,b,ne,hab⟩ := card_eq_two.mp (common_faces s.toValidCounts i j ij)
  have ha : face q i j a = true := (mem_filter.mp (hab.symm ▸
    (show a ∈ ({a,b}:Finset Vertex) by simp) : a ∈ univ.filter (fun j' => face q i j j' = true))).2
  have hb : face q i j b = true := (mem_filter.mp (hab.symm ▸
    (show b ∈ ({a,b}:Finset Vertex) by simp) : b ∈ univ.filter (fun j' => face q i j j' = true))).2
  by rw [← sum_filter,hab,sum_pair ne]; exact side_sum s hf ha hb ne hw

end T22.Price.Chart
