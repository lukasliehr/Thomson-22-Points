import T22.FaceContactCells
import T22.LocalStrongDomain

/-!
# Local saturation of contact edges

At threshold 0.470 the neighboring triangles are still empty. Two
distinct common neighbors of an edge lie on strictly opposite sides
of its plane through the origin. An all-contact mesh uses both sides.
-/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.FaceDraw Finset
namespace T22.FaceDraw.Weak
variable {Y : Config} {i j k l : L} {q : ℕ}

theorem flat_pair {x y : V} (hx : ‖x‖ = 1) (hxy : 0.470 ≤ ⟪x,y⟫)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a • x + b • y = 0) : a+b = 0 := by
  have he' := congrArg (fun v : V => ⟪x,v⟫) he
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,inner_zero_right] at he'
  linarith [mul_le_mul_of_nonneg_left hxy hb]

theorem cone_norm {x y z : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : 0.470 ≤ ⟪x,y⟫) (hxz : 0.470 ≤ ⟪x,z⟫) (hyz : 0.470 ≤ ⟪y,z⟫)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0.470*(a+b+c)^2 + 0.530*(a^2+b^2+c^2) ≤ ‖a • x + b • y + c • z‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq x,real_inner_self_eq_norm_sq y,real_inner_self_eq_norm_sq z,
    real_inner_comm x y,real_inner_comm x z,real_inner_comm y z,hx,hy,hz]
  linarith only [mul_le_mul_of_nonneg_left hxy (mul_nonneg ha hb),
    mul_le_mul_of_nonneg_left hxz (mul_nonneg ha hc),mul_le_mul_of_nonneg_left hyz (mul_nonneg hb hc)]

theorem cone_excluded {x y z w : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hxy : 0.470 ≤ ⟪x,y⟫) (hxz : 0.470 ≤ ⟪x,z⟫) (hyz : 0.470 ≤ ⟪y,z⟫)
    (hxw : ⟪x,w⟫ ≤ 0.795) (hyw : ⟪y,w⟫ ≤ 0.795) (hzw : ⟪z,w⟫ ≤ 0.795)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : 0 < c ∨ 0 < d) (he : a • x + b • y + c • z = d • w) : False := by
  have h := cone_norm hx hy hz hxy hxz hyz ha hb hc
  have g := congrArg (fun t : V => ⟪t,w⟫) he
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at g
  have hu : d ≤ 0.795*(a+b+c) := by
    linarith only [g,mul_le_mul_of_nonneg_left hxw ha,mul_le_mul_of_nonneg_left hyw hb,
      mul_le_mul_of_nonneg_left hzw hc]
  rw [he,norm_smul,hw,Real.norm_of_nonneg hd,mul_one] at h
  exact
    have hn' : 0 < a+b+c := hn.elim (fun h' => by linarith) (fun h' => by linarith)
    by linarith only [h, pow_le_pow_left₀ hd hu 2, sq_pos_of_pos hn',
      sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]

theorem det_bound {x y z : ℝ}
    (hx : 0.470 ≤ x) (hy : 0.470 ≤ y) (hz : 0.470 ≤ z)
    (ux : x ≤ 0.795) (uy : y ≤ 0.795) (uz : z ≤ 0.795) :
    0 < 1+2*x*y*z-x^2-y^2-z^2 :=
  have nn (u : ℝ) (a : 0.470 ≤ u) : 0 ≤ u := le_trans (by norm_num) a
  have sec (u : ℝ) (a : 0.470 ≤ u) (b : u ≤ 0.795) := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)
  have h := mul_le_mul uy uz (nn _ hz) (by norm_num)
  have x₀ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr ux)
  have y₀ := mul_le_mul_of_nonneg_left uz (sub_nonneg.mpr uy)
  by linarith only [sec _ hx ux,sec _ hy uy,sec _ hz uz,x₀,y₀,ux,uy,uz]

theorem bound_from_sign (s : Finset L) (f : L → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j < 0) : s.card ≤ 2 := by
  let g : s → Bool := fun i => decide (0 ≤ f i)
  have hg : Function.Injective g := by
    intro i j he
    exact
      have he' : 0 ≤ f i ↔ 0 ≤ f j := by simpa [g] using he
      Classical.byContradiction fun hne => (h i i.property j j.property (fun e => hne (Subtype.ext e))).not_ge
        (if hi : 0 ≤ f i then mul_nonneg hi (he'.mp hi)
         else mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hi) (le_of_not_ge (mt he'.mpr hi)))
  simpa using Fintype.card_le_of_injective g hg


def Near (Y : Config) (i j : L) := i ≠ j ∧ 0.470 ≤ ⟪Y i,Y j⟫

theorem Near.rev (h : Near Y i j) : Near Y j i :=
  ⟨h.1.symm,h.2.trans_eq (real_inner_comm _ _)⟩

theorem nonflat (h : Census.State Y q) (ij : Near Y i j) (ik : Near Y i k)
    (jk : Near Y j k) : vol (Y i) (Y j) (Y k) ≠ 0 :=
  have hv := det_bound ij.2 ik.2 jk.2 (h.cap _ _ ij.1) (h.cap _ _ ik.1) (h.cap _ _ jk.1)
  have e := detGram (Y i) (Y j) (Y k)
  fun hz => by
    simp only [real_inner_self_eq_norm_sq,h.minimal.1.2,hz] at e
    linarith only [hv,e]

theorem disjoint (h : Census.State Y q) (nc : NoCross Y 0.470)
    (ij : Near Y i j) (kl : Near Y k l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    {r s t u : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (e : r • Y i + s • Y j = t • Y k + u • Y l) : False :=
  have ne : r • Y i + s • Y j ≠ 0 := fun he =>
    (add_pos hr hs).ne' (flat_pair (h.minimal.1.2 i) ij.2 hr.le hs.le he)
  nc i j k l ij.1 ik il jk jl kl.1 ij.2 kl.2 _
    (open_arc hr hs ne) (by rw [e]; exact open_arc ht hu (e ▸ ne))

theorem opposite (h : Census.State Y q) (nc : NoCross Y 0.470)
    (ij : Near Y i j) (ik : Near Y i k) (jk : Near Y j k) (il : Near Y i l) (jl : Near Y j l)
    (kl : k ≠ l) : vol (Y k) (Y i) (Y j) * vol (Y l) (Y i) (Y j) < 0 :=
  have ⟨r,s,t,e⟩ := span (nonflat h ij ik jk) (Y l)
  have ne : vol (Y k) (Y i) (Y j) ≠ 0 := (vol_cycle _ _ _).trans_ne (nonflat h ij ik jk)
  have ne' : vol (Y l) (Y i) (Y j) ≠ 0 := (vol_cycle _ _ _).trans_ne (nonflat h ij il jl)
  have he : vol (Y l) (Y i) (Y j) = t*vol (Y k) (Y i) (Y j) :=
    by rw [e]; simp [vol]; ring
  have ht : t < 0 :=
    lt_of_not_ge fun ht =>
      have tp : 0 < t := lt_of_le_of_ne ht fun t₀ => ne' (by rw [he,← t₀,zero_mul])
      have a := h.minimal.1.2
      if hrs : 0 ≤ r ∧ 0 ≤ s then
          cone_excluded (a i) (a j) (a k) (a l) ij.2 ik.2 jk.2
            (h.cap _ _ il.1) (h.cap _ _ jl.1) (h.cap _ _ kl) hrs.1 hrs.2 ht zero_le_one (.inl tp)
            (by rw [one_smul]; exact e.symm)
      else if hr : 0 < r then disjoint h nc jl ik ij.1.symm jk.1 il.1.symm kl.symm (neg_pos.mpr (lt_of_not_ge (fun hs => hrs ⟨hr.le,hs⟩)))
          zero_lt_one hr tp (by rw [e]; module)
      else if hs : 0 < s then
        disjoint h nc il jk ij.1 ik.1 jl.1.symm kl.symm (neg_pos.mpr (lt_of_not_ge (fun hr => hrs ⟨hr,hs.le⟩)))
          zero_lt_one hs tp (by rw [e]; module)
      else
        cone_excluded (a i) (a j) (a l) (a k) ij.2 il.2 jl.2
          (h.cap _ _ ik.1) (h.cap _ _ jk.1) (h.cap _ _ kl.symm)
          (neg_nonneg.mpr (le_of_not_gt hr)) (neg_nonneg.mpr (le_of_not_gt hs)) zero_le_one ht
          (.inr tp) (by rw [e]; module)
  by rw [he,mul_left_comm,← sq]; exact mul_neg_of_neg_of_pos ht (sq_pos_of_ne_zero ne)

end T22.FaceDraw.Weak
