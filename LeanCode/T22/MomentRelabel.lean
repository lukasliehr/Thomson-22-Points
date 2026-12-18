import T22.FinalRows

/-! Reuse of an entire moment inequality. An actual graph permutation
carries every condition, including negative tests and threshold cuts.
No symmetry of the configuration is assumed. -/
noncomputable section
namespace T22.Moment
open Endgame Census Rank.Labels
open scoped RealInnerProductSpace Classical

variable {Y : Config} {g : ℕ} {r : Row} {σ : Equiv.Perm Vertex}

theorem relabel_state (h : State Y g) (hg : Iso g g σ) : State (Y ∘ σ) g :=
  have e : congruent (Y ∘ σ) Y := ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩
  have step (i j : Vertex) (hi : edge g i j = true) : edge g (σ i) (σ j) = true :=
    (hg i j).symm.trans hi
  ⟨hg.transport h.toMesh, h.minimal.relabel σ, (energy_congruent e).trans_le h.bound,
   lower_relabel σ h.lower, fun _ _ ne => h.strict _ _ (σ.injective.ne ne),
   fun i j ne t => (hg i j).trans (h.includes _ _ (σ.injective.ne ne) t),
   fun i j k a b c => h.independent _ _ _ (step i j a) (step i k b) (step j k c),
   fun i j k a b c =>
     let ⟨v,d,w,x,y,z,t,f⟩ := h.height _ _ _ (step i j a) (step i k b) (step j k c)
     ⟨v,d,w,x,y,z,t,fun u l p q => f u (σ l) (step i l p) (step j l q)⟩⟩

theorem strict_mark {r : Row} (Y : Config) (h : Realizes r.mesh Y) : ¬ Full Y (graph r) :=
  let ⟨i,hi,hi'⟩ := h.legal.nonempty
  have hlt := List.mem_range.mp hi
  have e : r.mesh.atEdge i ∈ r.mesh.edges := (edge_at hlt).symm ▸ List.getElem_mem hlt
  have he := (matches_row r _ _).mpr (Or.inl e)
  fun hf => (not_le_of_gt ((marking_edge Y hlt).mp hi')) (hf _ _ he)

theorem relabel_nonempty (h : ¬ Full Y g) (hg : Iso g g σ) : ¬ Full (Y ∘ σ) g :=
  fun hf => h fun i j e =>
    have t : edge g (σ.symm i) (σ.symm j) = true :=
      (hg _ _).trans (by simpa only [σ.apply_symm_apply] using e)
    by simpa only [Function.comp_apply,σ.apply_symm_apply] using hf _ _ t

abbrev Atom := Edge × ℕ

def slots (m : Mesh) : List Atom :=
  m.edges.map (fun e => (e,0)) ++ m.cuts.map (fun c => (c.1,c.2+1))

def test (Y : Config) : Atom → Bool
  | (e,0) => decide (product Y e < 0.475)
  | (e,t+1) => decide ((t:ℝ) ≤ 1000 * product Y e)

def readSlot (Y : Config) (w : Option Atom) := (w.map (test Y)).getD false

def transfer (σ : Equiv.Perm Vertex) (w : Atom) : Atom :=
  let x := σ w.1.1
  let y := σ w.1.2
  ((min x y,max x y),w.2)

def stamp (m : Mesh) (σ : Equiv.Perm Vertex) (i : ℕ) :=
  (slots m)[i]?.map (transfer σ)

theorem test_eq (m : Mesh) (Y : Config) :
    marking m Y = (slots m).map (test Y) := by
  simp only [marking,slots,List.map_append,List.map_map,Function.comp_def,test]

theorem sorted_dot (Y : Config) (i j : Vertex) :
    product Y (min i j,max i j) = ⟪Y i,Y j⟫ :=
  (le_total i j).elim
    (fun e => by rw [min_eq_left e,max_eq_right e]; rfl)
    (fun e => by rw [min_eq_right e,max_eq_left e]; exact real_inner_comm _ _)

theorem transfer_test (Y : Config) (σ : Equiv.Perm Vertex) :
    ∀ a : Atom, test Y (transfer σ a) = test (Y ∘ σ) a
  | (e,0) => by simp only [transfer,test,sorted_dot]; rfl
  | (e,k+1) => by simp only [transfer,test,sorted_dot]; rfl

theorem stamp_eval (m : Mesh) (Y : Config) (σ : Equiv.Perm Vertex) (i : ℕ) :
    readSlot Y (stamp m σ i) = (marking m (Y ∘ σ)).getD i false := by
  simp only [stamp, readSlot, test_eq, List.getD_eq_getElem?_getD,
    List.getElem?_map, Option.map_map,Function.comp_def,transfer_test]

def Matches (r : Row) (σ : Equiv.Perm Vertex) (c d : Condition) : Prop :=
  (c.inserted.map (stamp r.mesh σ)).Perm (d.inserted.map (stamp r.mesh (Equiv.refl _))) ∧
  (c.fixed.map (stamp r.mesh σ)).Perm (d.fixed.map (stamp r.mesh (Equiv.refl _))) ∧
  (c.group.map (stamp r.mesh σ)).Perm (d.group.map (stamp r.mesh (Equiv.refl _))) ∧
  c.minimum = d.minimum

theorem flag (Y : Config) (m : Mesh) (σ : Equiv.Perm Vertex)
    {c d : List ℕ} {b : Bool}
    (h : (c.map (stamp m σ)).Perm (d.map (stamp m (Equiv.refl _))))
    (e : ∀ i ∈ d, (marking m Y).getD i false = b) :
    ∀ i ∈ c, (marking m (Y ∘ σ)).getD i false = b :=
  fun i hi =>
    let ⟨j,hj,hij⟩ := List.mem_map.mp (h.mem_iff.mp (List.mem_map_of_mem hi))
    (stamp_eval m Y σ i).symm.trans
      ((congrArg (readSlot Y) hij.symm).trans ((stamp_eval m Y (Equiv.refl _) j).trans (e _ hj)))

theorem Matches.pull {c d : Condition} (h : Matches r σ c d)
    (hd : Holds (marking r.mesh Y) d) : Holds (marking r.mesh (Y ∘ σ)) c :=
  have e : c.group.countP (fun i => (marking r.mesh (Y ∘ σ)).getD i false) =
      d.group.countP (fun i => (marking r.mesh Y).getD i false) :=
    by simpa only [List.countP_map,Function.comp_def,stamp_eval] using!
      h.2.2.1.countP_eq (p := readSlot Y)
  ⟨flag Y r.mesh σ h.1 hd.1,flag Y r.mesh σ h.2.1 hd.2.1, h.2.2.2.trans_le (hd.2.2.trans_eq e.symm)⟩

end T22.Moment
