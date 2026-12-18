import T22.RefOrbitPair
import T22.RefComm
import T22.RankRoots

/-! Split the Gram bill on all 22 labels into the root constants,
231 unordered pairs and ordered-root terms at the three selected
vertices. All other angular rows are zero by construction. -/
noncomputable section
namespace T22.WeakOrbit
open Labelled Finset Rank.TripleSum

def edgeList : List Edge :=
  (List.finRange 22).flatMap fun i =>
    ((List.finRange 22).filter (fun j => decide (i < j))).map fun j => (i,j)

def above (e : Edge) : List Tri :=
  (roots.filter (fun i => decide (e.1 ≠ i ∧ e.2 ≠ i))).map fun i => (i,e)
def triList := edgeList.flatMap above

theorem flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem sum_filter {α : Type} (l : List α) (f : α → ℝ) (p : α → Prop) [DecidablePred p] :
    ((l.filter (fun a => decide (p a))).map f).sum =
      (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h,ih]

theorem map_sub {α : Type} (l : List α) (f h : α → ℝ) :
    (l.map (fun a => f a - h a)).sum = (l.map f).sum - (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem sum_edges (f : Edge → ℝ) :
    (edgeList.map f).sum = Rank.pairs (fun i j => f (i,j)) := by
  simp only [edgeList,flat,List.map_map,Function.comp_def,sum_filter,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange,Rank.pairs]

theorem absent (g : Chart) (Y : Config) (i j k : L) (e : i ∉ roots) :
    g.forms.roots Y i j k = 0 := by
  refine sum_eq_zero fun m _ => ?_
  simp [Chart.forms,Chart.root,Angular.expand,Angular.phi,Chart.feat,Chart.count,e]

theorem sum_above (g : Chart) (Y : Config) (e : Edge) :
    ((above e).map (Local.source g Y)).sum =
      shareSum (fun i j k => g.forms.roots Y k i j) e.1 e.2 := by
  rw [above,List.map_map]
  simp only [Function.comp_def,Local.source]
  rw [sum_filter,← List.sum_toFinset _ (by decide : roots.Nodup)]
  exact sum_subset (subset_univ _) (fun i _ hi => by
    rw [absent g Y i e.1 e.2 (fun e => hi (List.mem_toFinset.mpr e))]
    simp)

theorem tri_split (g : Chart) (Y : Config) :
    2 * (triList.map (Local.source g Y)).sum =
      Rank.TripleSum.triples (rootMixed (g.forms.roots Y)) := by
  rw [triList,flat,sum_edges]
  have h : (fun i j => ((above (i,j)).map (Local.source g Y)).sum) =
      shareSum (fun i j k => g.forms.roots Y k i j) :=
    funext fun i => funext fun j => sum_above g Y (i,j)
  rw [h,share_identity]
  have e (i j k : L) :
      2 * shares (fun i j k => g.forms.roots Y k i j) i j k = rootMixed (g.forms.roots Y) i j k := by
    have he := Unordered.root_swap g.forms Y
    simp only [shares,rootMixed,he i k j,he j k i,he k j i]
    ring
  simp only [Rank.TripleSum.triples,mul_sum,mul_ite,mul_zero,e]

theorem group_source (g : Chart) (Y : Config) (i j : L) :
    Group.source g Y (i,j) = rootPair (g.forms.roots Y) i j + 2*g.forms.zonal Y i j := by
  simp only [Group.source,K,allocated,diagonal,rootPair,extras,Chart.Zero,Polynomial.eval_zero,
    Data.shares,Chart.forms,sum_const_zero,ite_self,zero_add,sub_zero]
  ring

def overheadReal (g : Chart) (Y : Config) :=
  rootConst (g.forms.roots Y) + Labelled.trace (g.forms.zonal Y)

theorem actual_cost (g : Chart) (Y : Config) (ha : admissible Y) :
    (edgeList.map (Group.raw g Y)).sum - 2 * (triList.map (Local.source g Y)).sum ≤
      energy Y + overheadReal g Y := by
  have h₁ : 0 ≤ rootConst (g.forms.roots Y) + Rank.pairs (rootPair (g.forms.roots Y)) +
      Rank.TripleSum.triples (rootMixed (g.forms.roots Y)) :=
    (sum_nonneg fun i _ => g.forms.roots_nonneg ha i).trans_eq (root_identity _).symm
  have h₂ : 0 ≤ Labelled.trace (g.forms.zonal Y) + 2 * Rank.pairs (g.forms.zonal Y) :=
    (g.forms.zonal_nonneg ha).trans_eq (Rank.split_sum _ (Unordered.zonal_swap g.forms Y))
  have e : (edgeList.map (Group.source g Y)).sum =
      Rank.pairs (rootPair (g.forms.roots Y)) + 2*Rank.pairs (g.forms.zonal Y) := by
    rw [sum_edges]
    simp only [group_source,Rank.pairs_add,Rank.pairs_scale]
  have a : (edgeList.map (edgePrice Y)).sum = energy Y := sum_edges _
  rw [tri_split,show Group.raw g Y = fun z => edgePrice Y z - Group.source g Y z from rfl,
    map_sub,e,a,overheadReal]
  linarith only [h₁,h₂]

end T22.WeakOrbit
