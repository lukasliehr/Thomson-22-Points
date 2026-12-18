import T22.RefSixTickets

/-! The exceptional four-point correction equals its
charged triangular side after reindexing that side into canonical order.
The identity below uses the same signed words on both sides. -/
noncomputable section
namespace T22.Moment.QuadCharge
namespace Transfer
open Finset Labelled Labelled.Factory

def canonical (Y : Config) (t : Triple) :=
  readTicket Y (t, adjust t.1 t.2.1 t.2.2)

theorem zero_word (Y : Config) (t : Triple) : readTicket Y (t,0) = 0 :=
  have hz : ∀ n : Fin 35, signed 56 0 n.val = 0 := by decide +kernel
  by rw [read_eq]
     simp [read,hz]

theorem row (Y : Config) (i j : Label) :
    (∑ k, Q Y i j k) = ((labels i j).map (canonical Y)).sum :=
  have f (l : List Label) : (l.map (Q Y i j)).sum =
      (((l.filter fun k => decide (i<j ∧ j<k ∧ adjust i j k ≠ 0)).map
         fun k => (i,j,k)).map (canonical Y)).sum := by
    induction l with
    | nil => rfl
    | cons k l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      by_cases e : i < j ∧ j < k
      · by_cases z : adjust i j k = 0
        · have h : val3 0 (coord Y i j) (coord Y i k) (coord Y j k) = 0 :=
            zero_word Y (i,j,k)
          simp [Q,e,z,h]
        · simp [Q,e,z,canonical,readTicket]
      · have h : ¬(i<j ∧ j<k ∧ adjust i j k ≠ 0) := fun u => e ⟨u.1,u.2.1⟩
        simp only [Q,if_neg e,zero_add,decide_eq_false h,Bool.false_eq_true,if_false]
  by simpa only [labels,← List.sum_toFinset _ (List.nodup_finRange _),
       List.toFinset_finRange] using f (List.finRange 22)

theorem flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun i => ((f i).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_cons,List.sum_cons]

theorem all_rows (Y : Config) :
    (∑ i, ∑ j, ∑ k, Q Y i j k) = (keys.map (canonical Y)).sum :=
  by simp only [keys,flat,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange,row]

theorem bucket_agrees (Y : Config) (b : Bucket) (hb : b ∈ buckets) :
    canonical Y b.1 = ((unpack b).map (readTicket Y)).sum :=
  have h := List.all_eq_true.mp checked b hb
  have h' : ∀ n : Fin 35, coeff b.2 n = signed 56 (adjust b.1.1 b.1.2.1 b.1.2.2) n.val :=
    of_decide_eq_true h
  (read_eq Y b.1 _).trans ((congrArg (read Y b.1) (funext h').symm).trans
    (combine Y b.1 b.2).symm)

end Transfer
open Transfer

theorem total_eq (Y : Config) :
    (∑ i, ∑ j, ∑ k, Q Y i j k) = ((panels.flatMap Panel.tickets).map (readTicket Y)).sum :=
  calc
    _ = (keys.map (canonical Y)).sum := all_rows Y
    _ = (buckets.map fun b => canonical Y b.1).sum := by rw [keys_match, List.map_map]; rfl
    _ = (buckets.map fun b => ((unpack b).map (readTicket Y)).sum).sum :=
      congrArg List.sum (List.map_congr_left (bucket_agrees Y))
    _ = ((buckets.flatMap unpack).map (readTicket Y)).sum := (flat _ _ _).symm
    _ = _ := (permutation.map (readTicket Y)).sum_eq

end T22.Moment.QuadCharge
