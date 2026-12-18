import T22.FaceDrawDarts
/-! Build a contact map using angular rotation at every marked site. -/
noncomputable section
open T22.Drawing T22.DrawingCounts
open scoped Classical
namespace T22.FaceDraw.Seed
variable {Y : Config} (s : Seed Y) (d : Degrees Y)

def layout (s : Seed Y) (d : Degrees Y) :
    Map (Fin (nLinks Y)) (Fin s.nFaces) where
  src := head
  face := s.face
  step := s.step
  src_onto i :=
    let ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (neighbors Y i).card from
      Nat.lt_of_lt_of_le (by decide : 0 < 4) (d.lower i))
    let ⟨a,ha,_⟩ := head_surj (show Adj Y i j from hj)
    ⟨a,ha⟩
  face_onto := s.orbitIndex.surjective.comp Quotient.mk_surjective
  step_src := s.step_head
  step_face := s.face_step
  src_cycle := s.cycle_heads
  face_cycle := s.cycle_faces

theorem contact : Contacts Y (s.layout d) where
  simple := head_simple
  edges i j := ⟨fun h => head_surj (show Adj Y i j from h), fun ⟨a,h₁,h₂⟩ =>
    show Adj Y i j from h₁ ▸ h₂ ▸ endpoints_adj a⟩

def adjust (a : D Y) (x : L) : ℤ :=
  if a.1 then s.toll (head (rev a)) (head a) x else 0

def value (a : D Y) (k : Fin (nLinks Y)) : ℤ :=
  s.left (head a) (head (rev a)) (head (false,k)) (head (true,k)) +
    s.adjust a (head (false,k)) - s.adjust a (head (true,k))

theorem indicator (e k : Fin (nLinks Y)) :
    unitEdge (head (false,e)) (head (true,e)) (head (false,k)) (head (true,k)) =
      if k=e then 1 else 0 := by
  have h1 : head (false,e) = head (false,k) ∧ head (true,e) = head (true,k) ↔ k=e :=
    ⟨fun ⟨a,b⟩ => (congrArg Prod.snd (head_simple (false,e) (false,k) a b)).symm,
      fun he => by rw [he]; exact ⟨rfl,rfl⟩⟩
  exact
    have h2 : ¬ (head (false,e) = head (true,k) ∧ head (true,e) = head (false,k)) :=
      fun h => Bool.false_ne_true (congrArg Prod.fst
        (head_simple (false,e) (true,k) h.1 h.2))
    by simp only [unitEdge,h1,if_neg h2,sub_zero]

theorem jump (e k : Fin (nLinks Y)) :
    s.value (false,e) k - s.value (true,e) k = if k=e then 1 else 0 := by
  have h := s.jump_edge (endpoints_adj (false,e)) (endpoints_adj (false,k))
  simp only [value,adjust,rev,Bool.not_false,Bool.not_true,if_true,Bool.false_eq_true,if_neg,
    not_false_eq_true,indicator] at h ⊢
  linarith only [h]

def fan (s : Seed Y) (d : Degrees Y) : Fan (s.layout d) where
  K a k := s.value a k
  jump e k := by exact_mod_cast s.jump e k
  turn a := by
    refine ⟨fun k => ((s.flow (head a) (head (rev a)) k +
      s.adjust (s.step a) k - s.adjust a k : ℤ) : ℝ),fun k => ?_⟩
    have h := s.flow_rule (endpoints_adj a) (endpoints_adj (false,k))
    change (s.value (s.step a) k : ℝ) - s.value a k =
      ((s.flow (head a) (head (rev a)) (head (false,k)) +
          s.adjust (s.step a) (head (false,k)) - s.adjust a (head (false,k)) : ℤ) : ℝ) -
      ((s.flow (head a) (head (rev a)) (head (true,k)) +
          s.adjust (s.step a) (head (true,k)) - s.adjust a (head (true,k)) : ℤ) : ℝ)
    rw [← Int.cast_sub, ← Int.cast_sub, Int.cast_inj]
    simp only [value, s.step_head, s.step_target, show rev (false,k) = (true,k) by rfl] at h ⊢
    linarith only [h]

theorem read {a : D Y} {i j : L} (hi : head a = i) (hj : head (rev a) = j)
    (h : Adj Y j i) : head (rev (s.step a)) = s.follow j i h := by
  subst i
  subst j
  exact s.step_target _

theorem face_triangle {i j k : L} (hij : Adj Y i j) (hjk : Adj Y j k) (hki : Adj Y k i)
    (ho : s.orient i j k) : Triangle (s.layout d) i j k := by
  obtain ⟨a,ai,aj⟩ := head_surj hij
  have he := (s.read ai aj (back hij)).trans
    (s.consecutive hjk (back hij) hki ((s.rotate i j k) ▸ ho))
  exact
    have hj := (s.step_head a).trans aj
    have hk := (s.step_head (s.step a)).trans he
    have he' := (s.read hj he (back hjk)).trans (s.consecutive hki (back hjk) hij
      ((s.rotate k i j).trans ho))
    have he'' := (s.read hk he' (back hki)).trans (s.consecutive hij (back hki) hjk ho)
    ⟨a,ai,hj,hk,head_simple _ _ (((s.step_head _).trans he').trans ai.symm) (he''.trans aj.symm)⟩

theorem facial : Facial Y (s.layout d) := by
  intro i j k hij hjk hki
  by_cases h : s.orient i j k
  · exact Or.inl (s.face_triangle d hij hjk hki h)
  · exact Or.inr (s.face_triangle d (back hjk) (back hij) (back hki) (by
      rw [← s.rotate i k j,s.orient_swap (adj_ne hij) (adj_ne hki).symm (adj_ne hjk)]
      simpa using h))

end T22.FaceDraw.Seed
