import T22.FaceHull

/-! The orientation of a facial sector. -/
noncomputable section
open scoped RealInnerProductSpace
open T22.Drawing T22.DrawingCounts
namespace T22.FaceDraw
variable {a b c d x : V} {Y : Config} {i j k l m : L}

theorem after {n : ℕ} (x y : Fin n) (e : x ≠ y) (f : prv x ≠ y) :
    (prv x < x ∧ x < y) ∨ (x < y ∧ y < prv x) ∨ (y < prv x ∧ prv x < x) := by
  have h₀ : (prv x).val ≠ y.val := fun h => f (Fin.ext h)
  simp only [prv,Fin.lt_def] at h₀ ⊢
  split_ifs at h₀ ⊢ <;> omega

namespace Seed
variable (s : Seed Y)
include s

theorem sector (a : Adj Y k i) (b : Adj Y k j) (c : Adj Y k m)
    (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) (e : s.follow k i a = j) :
    (s.orient k j m → s.orient k j i ∧ s.orient k i m) ∧
    (s.orient k m i → s.orient k m j ∧ s.orient k j i) :=
  let r : Ray Y k := ⟨i,a⟩
  let t : Ray Y k := ⟨j,b⟩
  let u : Ray Y k := ⟨m,c⟩
  have ep : s.predecessor k r = t := Subtype.ext e
  have ord := after (s.index k r) (s.index k u)
    (fun h => im (congrArg Subtype.val ((s.index k).injective h)))
    (by rw [← s.index_pred,ep]; exact fun h => jm (congrArg Subtype.val ((s.index k).injective h)))
  have h :
      (s.prior k j i ∧ s.prior k i m) ∨ (s.prior k i m ∧ s.prior k m j) ∨
       (s.prior k m j ∧ s.prior k j i) := by
    simpa only [← s.index_pred,ep,s.index_lt,r,t,u] using ord
  ⟨fun ho => (s.position (adj_ne b) (adj_ne a) (adj_ne c) ij.symm jm im).2 ho h,
   fun ho => (s.position (adj_ne c) (adj_ne b) (adj_ne a) jm.symm im.symm ij.symm).2 ho
     (h.elim (fun e => .inr (.inl e)) fun h' =>
       h'.elim (fun e => .inr (.inr e)) (fun e => .inl e))⟩

theorem orient_of_real (h : 0 < vol (Y i) (Y j) (Y k)) : s.orient i j k :=
  (s.orient_pos i j k).mpr (s.keeps _ _ _ h)

theorem neg_of_real (h : vol (Y i) (Y j) (Y k) < 0)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ¬ s.orient i j k :=
  have hm := s.orient_of_real (i:=i) (j:=k) (k:=j)
    (by rw [vol_swap]; exact neg_pos.mpr h)
  fun e => by rw [s.orient_swap ij ik jk,e] at hm; contradiction

end Seed

theorem tangent {r t u : ℝ} (h : x = r • a + t • b + u • c) :
    vol c b x = r * vol c b a ∧ vol c x a = t * vol c b a := by
  rw [h]
  simp [vol]
  constructor <;> ring

namespace Ring4
variable (q : Ring4 Y i j k l)
include q

theorem no_inside (ha : admissible Y) (g : Gaps Y) (s : Seed Y)
    (h : s.follow k i (back q.ik) = j) (ori : 0 < vol (Y k) (Y j) (Y i))
    (im : i ≠ m) (jm : j ≠ m) (km : k ≠ m) :
    ¬Cone (Y i) (Y j) (Y k) (Y m) :=
  fun e =>
    have a : Adj Y k m := mem_neighbors.mpr ⟨km.symm,
      contact_cone (ha.2 k) (ha.2 i) (ha.2 j) (ha.2 m) (adj_bound (back q.ik)) (adj_bound (back q.jk)) e⟩
    have ⟨r,t,u,hr,ht,hu,he⟩ := e
    have hr' : 0 < r := lt_of_le_of_ne hr fun z => no_endpoint ha g q.jk jm km ht hu zero_lt_one
      (by simpa [← z] using he.symm)
    have ht' : 0 < t := lt_of_le_of_ne ht fun z => no_endpoint ha g q.ik im km hr hu zero_lt_one
      (by simpa [← z] using he.symm)
    have f := s.sector (back q.ik) (back q.jk) a q.ne im jm h
    have ⟨u₁,u₂⟩ := tangent he
    have h₁ := s.orient_of_real ((mul_pos hr' ori).trans_eq u₁.symm)
    have h₂ := s.orient_of_real ((mul_pos ht' ori).trans_eq u₂.symm)
    have bad := (f.1 h₁).2
    by rw [s.orient_swap (adj_ne a) (adj_ne (back q.ik)) im.symm,h₂] at bad; contradiction

end Ring4
end T22.FaceDraw
