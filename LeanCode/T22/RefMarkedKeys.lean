import T22.RefMarkedBase

noncomputable section
namespace T22.Moment.MarkCharge.Route
open Finset Labelled Labelled.Factory
open QuadCharge.Transfer (flat)
open scoped RealInnerProductSpace

def entries (i j k : Label) : List Key :=
  if i < j ∧ j < k then [((i,j,k),0),((i,j,k),1),((i,j,k),2),((i,j,k),3)] else []

def keys : List Key :=
  (List.finRange 22).flatMap fun i => (List.finRange 22).flatMap fun j =>
    (List.finRange 22).flatMap (entries i j)

theorem row (b : Bank) (w : ℕ) (Y : Config) (i j k : Label) :
    Q b w Y i j k = ((entries i j k).map (value b w Y)).sum :=
  if h : i < j ∧ j < k then by
    simp [Q,entries,h,value,slotWord,gate,on,evalWord,Fin.sum_univ_three,add_assoc]
    have e {p : Prop} {a b : Decidable p} {x : ℝ} : @ite ℝ p a x 0 = @ite ℝ p b x 0 :=
      by rw [Subsingleton.elim a b]
    exact congrArg₂ (· + ·) e (congrArg₂ (· + ·) e e)
  else by simp [Q,entries,h]

theorem total (b : Bank) (w : ℕ) (Y : Config) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) = (keys.map (value b w Y)).sum :=
  by simp only [keys,flat,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange,row]

def keep (b : Bank) (q : Key) := slotWord b q != 0

theorem zero (b : Bank) (w : ℕ) (Y : Config) (q : Key) (e : keep b q = false) :
    value b w Y q = 0 :=
  have he : slotWord b q = 0 := by simpa [keep] using e
  have hz : ∀ n : Fin 35, signed 64 0 n.val = 0 := by decide +kernel
  by simp [value,he,gate,read_eq,read,hz]

theorem filtered (b : Bank) (w : ℕ) (Y : Config) (l : List Key) :
    ((l.filter (keep b)).map (value b w Y)).sum = (l.map (value b w Y)).sum := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    cases e : keep b q
    · simp only [List.filter_cons,e,Bool.false_eq_true,if_false,ih,List.map_cons,
        List.sum_cons,zero b w Y q e,zero_add]
    · simp only [List.filter_cons,e,if_true,ih,List.map_cons,List.sum_cons]

end T22.Moment.MarkCharge.Route
