import T22.TightCntIncidence
import T22.FaceMapSize

/-! Three-sided face walks correspond exactly to the directed triangles.
Each clique contributes three and only three starting darts. -/
noncomputable section
namespace T22.TightCnt
open T22.DrawingCounts
open Rank hiding gram degree neighbors
open Drawing T22.Rank.TripleSum T22.ForceLocal Finset
open scoped Classical

variable {E F : Type} {Y : Config} {M : Map E F}
  {i j k : I}

theorem triangle_end (h : Contacts Y M) (d : Dart E)
    (t : Triangle M (M.src d) (M.src (rev d)) k) : M.src (M.step (M.step d)) = k :=
  let ⟨e,he,hr,hk,_⟩ := t
  have eq : e = d := h.simple _ _ he ((M.step_src _).symm.trans hr)
  eq ▸ hk

theorem faces_limit (h : Contacts Y M) (fac : Facial Y M) : EdgeCommon Y :=
  fun x y hx =>
    let ⟨d,hd,he⟩ := (h.edges _ _).mp hx
    let third := fun d => M.src (M.step (M.step d))
    have sub : neighbors Y x ∩ neighbors Y y ⊆ {third d,third (rev d)} :=
      fun u hu =>
        let ⟨a,b⟩ := mem_inter.mp hu
        (fac x y u hx b (h.reverse a)).elim
          (fun t => mem_insert.mpr (Or.inl (triangle_end h d (by simpa only [hd,he] using t)).symm))
          (fun t => mem_insert.mpr (Or.inr (mem_singleton.mpr
            (triangle_end h (rev d) (by simpa only [rev_rev,hd,he] using t.turn)).symm)))
    (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

def oriented (M : Map E F) (i j k : I) : ℝ :=
  if Triangle M i j k then 1 else 0

def match3 (Y : Config) (i j k : I) :=
  contact Y i j * contact Y i k * contact Y j k

theorem tri_contacts (h : Contacts Y M) (t : Triangle M i j k) :
    match3 Y i j k = 1 :=
  have a := t.corner.adj h
  have b := t.turn.corner.adj h
  by simp only [match3,contact_as,
    if_pos (show j ∈ neighbors Y i from a.1),if_pos (show k ∈ neighbors Y j from a.2),
    if_pos (show k ∈ neighbors Y i from h.reverse b.2),one_mul]

variable [Fintype E]

theorem tri_oriented (h : Contacts Y M) (hd : Degrees Y) (fac : Facial Y M) (i j k : I) :
    match3 Y i j k = oriented M i j k + oriented M j i k :=
  have both : ¬(Triangle M i j k ∧ Triangle M j i k) :=
    fun e => e.1.corner.not_rev h hd e.2.turn.turn.corner
  if ht : Triangle M i j k then
    by simp only [tri_contacts h ht,oriented,if_pos ht,
      if_neg (show ¬ Triangle M j i k from fun w => both ⟨ht,w⟩),add_zero]
  else if hr : Triangle M j i k then
    have he : match3 Y i j k = match3 Y j i k := by
      simp only [match3,contact_swap Y i j,mul_right_comm]
    by simp only [he,tri_contacts h hr,oriented,if_pos hr,if_neg ht,zero_add]
  else
    have no : ¬(j ∈ neighbors Y i ∧ k ∈ neighbors Y i ∧ k ∈ neighbors Y j) :=
      fun e => (fac i j k e.1 e.2.2 (h.reverse e.2.1)).elim ht (fun t => hr t.turn)
    by
      simp only [match3,contact_as,oriented,if_neg hr,if_neg ht]
      split_ifs <;> first | exact False.elim (no ⟨by assumption,by assumption,by assumption⟩) | norm_num

variable [Fintype F] [DecidableEq E] [DecidableEq F]

omit [Fintype F] in
theorem face_cycle3 (h : Contacts Y M) (hd : Degrees Y) (d : Dart E) :
    (boundary M (M.face d)).card = 3 ↔ M.step (M.step (M.step d)) = d :=
  ⟨fun he =>
    have p : M.step d ≠ d := fun e => h.no_loop d (congrArg M.src e)
    have q : M.step (M.step d) ≠ d := fun e => h.no_return hd d (congrArg M.src e)
    have r : M.step (M.step d) ≠ M.step d := fun e => p (M.step.injective e)
    let s : Finset (Dart E) := {M.step (M.step d),M.step d,d}
    have size : s.card = 3 := by simp [s,p,q,r]
    have sub : s ⊆ boundary M (M.face d) := by
      intro e et
      exact (mem_insert.mp et).elim (fun v => by simp [v,M.step_face]) fun t =>
        (mem_insert.mp t).elim (fun v => by simp [v,M.step_face])
          fun v => by simp [mem_singleton.mp v]
    have eq := eq_of_subset_of_card_le sub (he.le.trans size.ge)
    have h₁ : M.step (M.step (M.step d)) ∈ s := by
      rw [eq]
      simp [M.step_face]
    (mem_insert.mp h₁).elim (fun e => False.elim (r (M.step.injective e)))
      fun hh => (mem_insert.mp hh).elim (fun e => False.elim (q (M.step.injective e)))
        fun e => mem_singleton.mp e,
   fun he => le_antisymm (three_close M d he) (h.three hd _)⟩

end T22.TightCnt
