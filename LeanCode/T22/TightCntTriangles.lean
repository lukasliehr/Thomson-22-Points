import T22.TightCntFaces

/-! Each graph triangle contributes exactly three oriented darts. -/
noncomputable section
namespace T22.TightCnt
open T22.DrawingCounts
open Rank hiding gram degree neighbors
open Drawing T22.Rank.TripleSum T22.ForceLocal Finset CAP.ThreePoint
open scoped Classical

variable {E F : Type} {Y : Config} {M : Map E F}

def directedSet (M : Map E F) : Finset (I × I × I) :=
  univ.filter fun p => Triangle M p.1 p.2.1 p.2.2

theorem directed_total (M : Map E F) :
    sum3 (oriented M) = ((directedSet M).card : ℝ) :=
  calc
    _ = ∑ p : I × I × I, if Triangle M p.1 p.2.1 p.2.2 then (1:ℝ) else 0 := by
      simp only [Fintype.sum_prod_type,oriented,sum3]
    _ = _ := by rw [sum_boole,directedSet]

theorem distinct_oriented (h : Contacts Y M) (i j k : I) :
    (if Distinct3 i j k then oriented M i j k else 0) = oriented M i j k :=
  if t : Triangle M i j k then
    have ht := t.corner.adj h
    have ht' := t.turn.corner.adj h
    if_pos ⟨(mem_neighbors.mp ht.1).1.symm,(mem_neighbors.mp ht'.2).1,
      (mem_neighbors.mp ht.2).1.symm⟩
  else by simp [oriented,t]

variable [Fintype E]

theorem mixed_orientation (h : Contacts Y M) (hd : Degrees Y) (fac : Facial Y M)
    (i j k : I) : rootMixed (oriented M) i j k = 3 * match3 Y i j k :=
  have e : match3 Y i k j = match3 Y i j k := by
    simp only [match3,contact_swap Y k j,mul_comm,mul_assoc]
  have e' : match3 Y j k i = match3 Y i j k := by
    simp only [match3,contact_swap Y k i,contact_swap Y j i,mul_comm,mul_assoc,mul_left_comm]
  by
    unfold rootMixed
    linarith only [e,e',tri_oriented h hd fac i j k,tri_oriented h hd fac i k j,
      tri_oriented h hd fac j k i]

theorem triple_count (h : Contacts Y M) (hd : Degrees Y) (fac : Facial Y M) :
    3 * triples (match3 Y) = ((directedSet M).card : ℝ) :=
  have e := split_triple (oriented M)
  by
    simp only [distinct_oriented h] at e
    exact (show 3 * triples (match3 Y) = triples (rootMixed (oriented M)) by
      simp only [triples,mixed_orientation h hd fac,mul_sum,mul_ite,mul_zero]).trans
        (e.symm.trans (directed_total M))

variable [Fintype F] [DecidableEq E] [DecidableEq F]

def closed (M : Map E F) := univ.filter fun d => (boundary M (M.face d)).card = 3

omit [Fintype F] in
theorem closed_bij (h : Contacts Y M) (hd : Degrees Y) :
    (closed M).card = (directedSet M).card := by
  exact card_bij (fun d _ => (M.src d,M.src (M.step d),M.src (M.step (M.step d))))
    (fun d hd' => mem_filter.mpr ⟨mem_univ _, d,rfl,rfl,rfl,
      (face_cycle3 h hd d).mp (mem_filter.mp hd').2⟩)
    (fun a _ b _ e => h.simple a b (Prod.mk.inj e).1
      ((M.step_src a).symm.trans (((Prod.mk.inj (Prod.mk.inj e).2).1).trans (M.step_src b))))
    (fun ⟨i,j,k⟩ ht =>
      let ⟨d,a,b,c,e⟩ := (show Triangle M i j k from (mem_filter.mp ht).2)
      ⟨d,mem_filter.mpr ⟨mem_univ _,(face_cycle3 h hd d).mpr e⟩,
        congrArg₂ Prod.mk a (congrArg₂ Prod.mk b c)⟩)

omit [DecidableEq E] in
theorem closed_card (M : Map E F) : (closed M).card = 3 * numFaces M 3 :=
  let f (d : Dart E) : ℕ := if (boundary M (M.face d)).card = 3 then 1 else 0
  have group (a : F) : ∑ d ∈ boundary M a, f d =
      3 * (if (boundary M a).card = 3 then 1 else 0) := by
    rw [sum_congr rfl (fun d (hd : d ∈ boundary M a) =>
      show f d = (if (boundary M a).card = 3 then 1 else 0) by simp only [f,mem_boundary.mp hd])]
    split_ifs with e <;> simp [e]
  have gg := (sum_fiberwise univ M.face f).symm.trans
    (sum_congr (s₁ := univ) rfl (fun a _ => group a))
  by
    rw [← mul_sum,sum_boole,Nat.cast_id] at gg
    simpa [closed,numFaces] using gg

theorem faces_match (h : Contacts Y M) (hd : Degrees Y) (fac : Facial Y M) :
    triples (match3 Y) = (numFaces M 3 : ℝ) := by
  have ht := triple_count h hd fac
  exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0)
    (ht.trans (by exact_mod_cast (closed_bij h hd).symm.trans (closed_card M)))

end T22.TightCnt
