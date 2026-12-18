import T22.Bindings
import T22.FaceMapDegrees

/-! Transfer contact, degree and triangle conditions to the boolean word.
All assertions use the original inner products. -/
noncomputable section
open scoped RealInnerProductSpace Classical
namespace T22.Endgame
open DrawingCounts

variable {m : Mesh} {Y : Config} {i j : ℕ}

theorem edge_at (hi : i < m.edges.length) : m.atEdge i = m.edges[i] := by
  simp only [Mesh.atEdge, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

theorem marking_edge (Y : Config) (hi : i < m.edges.length) :
    (marking m Y).getD i false = true ↔ product Y (m.atEdge i) < 0.475 :=
  have hm : i < (m.edges.map fun e => decide (product Y e < 0.475)).length :=
    by simpa only [List.length_map] using hi
  by simp only [marking, List.getD_eq_getElem?_getD, List.getElem?_append_left hm,
    List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
    decide_eq_true_iff, edge_at hi]

def other (m : Mesh) (v : Fin 22) (k : ℕ) : Fin 22 :=
  if (m.atEdge k).1 = v then (m.atEdge k).2 else (m.atEdge k).1

def IncludesContacts (m : Mesh) (Y : Config) : Prop :=
  ∀ i j, i ≠ j → 0.475 ≤ ⟪Y i,Y j⟫ → m.adj i j

def Independent (m : Mesh) (Y : Config) : Prop :=
  ∀ i j k, m.adj i j → m.adj i k → m.adj j k →
    ⟪Y i,Y j⟫ < 0.475 → 0.475 ≤ ⟪Y i,Y k⟫

theorem contact_index {v w : Fin 22} (h : IncludesContacts m Y)
    (hw : w ∈ neighbors Y v) :
    ∃ i ∈ m.incident v, (marking m Y).getD i false ≠ true ∧ other m v i = w :=
  let ⟨hn,he⟩ := mem_neighbors.mp hw
  (h v w hn.symm he).elim
    (fun f =>
      let ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp f
      have e : m.atEdge k = (v,w) := (edge_at hk).trans eq
      ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [e]⟩,
       fun a => (not_lt_of_ge he) (by simpa only [e,product] using (marking_edge Y hk).mp a),
       by simp [other,e]⟩)
    (fun f =>
      let ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp f
      have e : m.atEdge k = (w,v) := (edge_at hk).trans eq
      ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [e]⟩,
       fun a => (not_lt_of_ge he) (by simpa only [e,product,real_inner_comm (Y w) (Y v)] using (marking_edge Y hk).mp a),
       by simp [other,e,hn]⟩)

theorem enough_contacts {v : Fin 22} (h : IncludesContacts m Y)
    (hd : 4 ≤ degree Y v) :
    (m.incident v).countP (fun i => (marking m Y).getD i false) + 4 ≤ (m.incident v).length :=
  let p := fun i => (marking m Y).getD i false
  let keep := fun i => decide (¬ p i = true)
  let l := (m.incident v).filter keep
  have sub : neighbors Y v ⊆ l.toFinset.image (other m v) :=
    fun _ hw =>
      let ⟨i,hi,e,k⟩ := contact_index h hw
      Finset.mem_image.mpr ⟨i,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩),k⟩
  have four : 4 ≤ (m.incident v).countP keep :=
    ((hd.trans (Finset.card_le_card sub)).trans Finset.card_image_le).trans
      ((List.toFinset_card_le l).trans_eq List.countP_eq_length_filter.symm)
  (Nat.add_le_add_left four _).trans_eq (List.length_eq_countP_add_countP p).symm

theorem no_two (h : Independent m Y) (a b : Edge)
    (ha : m.adj a.1 a.2) (hb : m.adj b.1 b.2)
    (ua : product Y a < 0.475) (ub : product Y b < 0.475)
    (f : (a.1 = b.1 ∧ m.adj a.2 b.2) ∨ (a.1 = b.2 ∧ m.adj a.2 b.1) ∨
         (a.2 = b.1 ∧ m.adj a.1 b.2) ∨ (a.2 = b.2 ∧ m.adj a.1 b.1)) : False :=
  have rev (i j : Fin 22) (e : m.adj i j) : m.adj j i := Or.symm e
  have ta : ⟪Y a.1,Y a.2⟫ < 0.475 := ua
  have wa : ⟪Y a.2,Y a.1⟫ < 0.475 := (real_inner_comm _ _).trans_lt ua
  have wb : ⟪Y b.2,Y b.1⟫ < 0.475 := (real_inner_comm _ _).trans_lt ub
  f.elim (fun ⟨e,g⟩ => (not_le_of_gt ub) (h _ _ _ (e ▸ ha) hb g (e ▸ ta)))
    (fun f' => f'.elim (fun ⟨e,g⟩ => (not_le_of_gt wb) (h _ _ _ (e ▸ ha) (rev _ _ hb) g (e ▸ ta)))
    (fun f'' => f''.elim (fun ⟨e,g⟩ => (not_le_of_gt ub) (h _ _ _ (e ▸ rev _ _ ha) hb g (e ▸ wa)))
      (fun ⟨e,g⟩ => (not_le_of_gt wb) (h _ _ _ (e ▸ rev _ _ ha) (rev _ _ hb) g (e ▸ wa)))))

theorem no_triangle (h : Independent m Y) (ht : m.together i j = true)
    (ha : (marking m Y).getD i false = true) (hb : (marking m Y).getD j false = true) : False :=
  have facts : i < m.edges.length ∧ j < m.edges.length ∧
      let a := m.atEdge i
      let b := m.atEdge j
      (a.1 = b.1 ∧ m.adj a.2 b.2) ∨ (a.1 = b.2 ∧ m.adj a.2 b.1) ∨
      (a.2 = b.1 ∧ m.adj a.1 b.2) ∨ (a.2 = b.2 ∧ m.adj a.1 b.1) :=
    have f := (Bool.and_eq_true _ _).mp ht
    have g := (Bool.and_eq_true _ _).mp f.1
    ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp g.1).1,
     of_decide_eq_true ((Bool.and_eq_true _ _).mp g.1).2,
     by simpa [Mesh.adj,or_assoc] using f.2⟩
  have connected (k : ℕ) (e : k < m.edges.length) : m.adj (m.atEdge k).1 (m.atEdge k).2 :=
    Or.inl ((edge_at e).symm ▸ List.getElem_mem e)
  no_two h _ _ (connected _ facts.1) (connected _ facts.2.1)
    ((marking_edge Y facts.1).mp ha) ((marking_edge Y facts.2.1).mp hb) facts.2.2


end T22.Endgame
