import T22.FaceClean

/-! A three-cycle formed by any added edge has at most one particle in
its small region. If that particle exists, its contact degree is at most
three, since every contact leaving the region would meet a boundary arc. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts Finset
namespace T22.FaceDraw
variable {a b c d x y z : V} {Y : Config} {i j k l m n : L}

theorem as_ray (h : Cone a b c x) (hx : ‖x‖ = 1) :
    Nonempty (Drawing.Ray ![a,b,c] x) :=
  have ⟨r,s,t,hr,hs,ht,e⟩ := h
  have hp : 0 < r+s+t := lt_of_not_ge fun hn =>
    have ex : x = 0 := by rw [e,show r=0 by linarith,show s=0 by linarith,show t=0 by linarith]; simp
    by simp [ex] at hx
  let d := (r+s+t)⁻¹
  have hd : 0 < d := inv_pos.mpr hp
  ⟨⟨![d*r,d*s,d*t],
    fun a => by fin_cases a <;> simp <;> positivity,
    by simp [Fin.sum_univ_three,← mul_add,d,inv_mul_cancel₀ hp.ne'],
    d,hd,by rw [e]; simp [Fin.sum_univ_three,smul_add,mul_smul]⟩⟩

theorem thin_cone (ha : admissible Y) (g : Gaps Y)
    (ij : 0.334978 ≤ ⟪Y i,Y j⟫) (ik : 0.334978 ≤ ⟪Y i,Y k⟫)
    (jk : 0.334978 ≤ ⟪Y j,Y k⟫)
    (hm : m ∉ ({i,j,k} : Finset L)) (hn : n ∉ ({i,j,k} : Finset L))
    (u : Cone (Y i) (Y j) (Y k) (Y m)) (v : Cone (Y i) (Y j) (Y k) (Y n)) : m = n :=
  have hc : Corners ![Y i,Y j,Y k] 0.334978 :=
    ⟨fun a => by fin_cases a <;> simp [ha.2],
     fun a b h => by
       fin_cases a <;> fin_cases b <;> simp at h ⊢ <;>
         first | exact ij | exact ik | exact jk | exact ij.trans_eq (real_inner_comm _ _)
               | exact ik.trans_eq (real_inner_comm _ _) | exact jk.trans_eq (real_inner_comm _ _)⟩
  have hh (l : L) (hl : l ∉ ({i,j,k} : Finset L)) :
      ∀ a, ⟪(![Y i,Y j,Y k] : Fin 3 → V) a,Y l⟫ ≤ 0.795 :=
    fun a => by fin_cases a <;> simp <;> exact (g.cap _ _ (by grind)).le
  have ⟨um⟩ := as_ray u (ha.2 _)
  have ⟨vn⟩ := as_ray v (ha.2 _)
  Classical.byContradiction fun ne =>
    um.unique_inside vn hc (ha.2 _) (ha.2 _) (hh _ hm) (hh _ hn) (g.cap _ _ ne).le

theorem empty_cycle (ha : admissible Y) (g : Gaps Y) (hd : Degrees Y)
    (ij : 0.334978 ≤ ⟪Y i,Y j⟫) (ik : 0.334978 ≤ ⟪Y i,Y k⟫)
    (jk : 0.334978 ≤ ⟪Y j,Y k⟫)
    (a : Clean Y i j) (b : Clean Y i k) (c : Clean Y j k)
    (ne : vol (Y i) (Y j) (Y k) ≠ 0) (hl : l ∉ ({i,j,k} : Finset L)) :
    ¬Cone (Y i) (Y j) (Y k) (Y l) :=
  fun u =>
    have sub : neighbors Y l ⊆ ({i,j,k} : Finset L) :=
      fun m e => Classical.byContradiction fun hm =>
        have adj : Adj Y l m := e
        have out : ¬Cone (Y i) (Y j) (Y k) (Y m) :=
          fun v => adj_ne adj (thin_cone ha g ij ik jk hl hm u v)
        have ⟨z,hz,hp,h⟩ := exit u out ne (unit_pos (ha.2 l)) (lt_of_lt_of_le (by norm_num) (adj_bound adj))
        have no (x y : L) (cl : Clean Y x y)
            (x' : x ∈ ({i,j,k} : Finset L)) (y' : y ∈ ({i,j,k} : Finset L))
            (w : Side (Y x) (Y y) z) :=
          cl l m (fun t => hl (t ▸ x')) (fun t => hm (t ▸ x')) (fun t => hl (t ▸ y'))
            (fun t => hm (t ▸ y')) adj z (pos_path hp) w hz
        h.elim (no i j a (by simp) (by simp)) fun e =>
          e.elim (no j k c (by simp) (by simp)) (no k i b.swap (by simp) (by simp))
    have lt : ({i,j,k} : Finset L).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
    (by decide : ¬ 4 ≤ 3) ((hd.lower l).trans ((card_le_card sub).trans lt))

end T22.FaceDraw
