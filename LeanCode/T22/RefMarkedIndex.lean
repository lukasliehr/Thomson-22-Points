import T22.RefMarkedTransfer
import CAP.Core.PackedLinSound

/-! Sparse checks for ticket and conditional bank indices. A packed
occurrence histogram replaces pairwise ticket comparisons. -/
noncomputable section
namespace T22.Moment.MarkCharge.Fast
open Finset CAP Route

def histogram (l : List ℕ) : ℕ := (l.map (fun i => 1 <<< (16*i))).sum

def covers (n : ℕ) (l : List ℕ) : Bool :=
  Nat.blt l.length (2^16) && l.all (fun i => Nat.blt i n) && histogram l == ones 16 n

theorem hist_eq {n : ℕ} {l : List ℕ} (hl : ∀ i ∈ l, i < n) :
    histogram l = packSum 16 n (fun i => l.count i) := by
  induction l with
  | nil => simp [histogram,packSum]
  | cons j l ih =>
    have h := hl j List.mem_cons_self
    have e : (fun i => (j::l).count i) = fun i => l.count i + (if i = j then 1 else 0) :=
      by funext i; simp only [List.count_cons,beq_iff_eq,eq_comm (a := j)]
    have u : packSum 16 n (fun i => if i = j then 1 else 0) = 1 <<< (16*j) := by
      rw [Nat.shiftLeft_eq,packSum]
      simp [ite_mul,sum_ite_eq',mem_range,h]
    rw [e,packSum_add,u,← ih (fun i hi => hl i (List.mem_cons_of_mem j hi))]
    simp only [histogram,List.map_cons,List.sum_cons,add_comm]

theorem covers_perm {n : ℕ} {l : List ℕ} (h : covers n l = true) :
    l.Perm (List.range n) :=
  let ⟨hu,he⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hs,hr⟩ := Bool.and_eq_true_iff.mp hu
  have hl : ∀ i ∈ l, i < n := fun i hi => Nat.blt_eq.mp (List.all_eq_true.mp hr i hi)
  have eq : packSum 16 n (fun i => l.count i) = packSum 16 n (fun _ => 1) :=
    by rw [←hist_eq hl,←ones_eq _ _ (by decide)]; exact eq_of_beq he
  have hi := packSum_injective 16 n _ _
    (fun _ _ => List.count_le_length.trans_lt (Nat.blt_eq.mp hs)) (fun _ _ => by decide) eq
  List.perm_iff_count.mpr fun i => by
    rw [List.count_range]
    split
    · exact hi i ‹_›
    · exact List.count_eq_zero_of_not_mem fun h' => ‹¬ i < n› (hl i h')

def address (q : Key) : ℕ := 4*(q.1.2.1.val*22 + q.1.2.2.val) + q.2.val
def offset (q : Key) : ℕ := q.1.1.val*1936 + address q
def sorted (q : Key) := q.1.1 < q.1.2.1 ∧ q.1.2.1 < q.1.2.2
instance (q : Key) : Decidable (sorted q) := by unfold sorted; infer_instance

theorem address_lt (q : Key) : address q < 1936 := by unfold address; omega
theorem offset_lt (q : Key) : offset q < 42592 := by
  have := address_lt q
  unfold offset
  omega

theorem offset_inj : Function.Injective offset := by
  intro q r h
  unfold offset address at h
  exact Prod.ext (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega))
    (Fin.ext (by omega)))) (Fin.ext (by omega))

def atRow (b : Bank) (i : ℕ) := b.rows.getD i 0
def position (b : Bank) (q : Key) := slot 16 (atRow b q.1.1.val) (address q)
def dense (b : Bank) := ((List.range 22).map fun i => atRow b i <<< (30976*i)).sum
def sparse (b : Bank) (l : List Key) :=
  (l.map fun q => position b q <<< (16 * offset q)).sum

open Labelled.Factory
def certifies (b : Bank) (l : List Key) : Bool :=
  pick b.words 0 == 0 &&
  (List.range 22).all (fun i => Nat.blt (atRow b i) (1 <<< 30976)) &&
  l.all (fun q => decide (sorted q)) &&
  decide ((l.map offset).IsChain (· < ·)) &&
  sparse b l == dense b

theorem pos_eq (b : Bank) (q : Key) : slotWord b q = pick b.words (position b q) := by
  obtain ⟨⟨i,j,k⟩,p⟩ := q
  fin_cases p <;> simp [slotWord,adjust,weakAdjust,position,address,atRow,add_assoc]

theorem toPacked (b : Bank) : dense b = packSum 30976 22 (atRow b) := by
  rw [dense,packSum,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [Nat.shiftLeft_eq]

theorem dense_position (b : Bank) (h : ∀ i < 22, atRow b i < 2^30976) (q : Key) :
    slot 16 (dense b) (offset q) = position b q := by
  rw [offset,← slot_row 16 1936 _ _ _ (address_lt q), toPacked]
  change slot 16 (slot 30976 _ q.1.1.val) _ = _
  rw [slot_packSum _ _ _ h _ q.1.1.isLt]
  rfl


theorem decompose (b : Bank) (l : List Key) (h : ∀ i < 22, atRow b i < 2^30976)
    (hd : l.Nodup) :
    sparse b l = packSum 16 42592 (fun i =>
      if i ∈ l.toFinset.image offset then slot 16 (dense b) i else 0) := by
  let s := l.toFinset.image offset
  have hs : s ⊆ range 42592 :=
    fun _ hi => by
      obtain ⟨q,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (offset_lt q)
  have he : (range 42592).filter (· ∈ s) = s :=
    by ext i; exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  let f := fun i => slot 16 (dense b) i * 2^(16*i)
  have eq : ∑ i ∈ s, f i = ∑ q ∈ l.toFinset, f (offset q) :=
    sum_image (fun _ _ _ _ h => offset_inj h)
  rw [sparse,← List.sum_toFinset _ hd,packSum]
  simp only [Nat.shiftLeft_eq,ite_mul,zero_mul]
  change _ = ∑ i ∈ range 42592, if i ∈ s then f i else 0
  rw [←sum_filter,he,eq]
  exact sum_congr rfl fun q _ => by simp only [f,dense_position _ h]

theorem certify_support (b : Bank) (l : List Key) (h : certifies b l = true) :
    l.Nodup ∧ (∀ q ∈ l, sorted q) ∧ (∀ q ∉ l, keep b q = false) := by
  obtain ⟨hu,he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hu
  obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨hz,hr⟩ := Bool.and_eq_true_iff.mp hw
  have h₀ : pick b.words 0 = 0 := eq_of_beq hz
  have hrow : ∀ i < 22, atRow b i < 2^30976 := fun i hi =>
    by simpa only [Nat.shiftLeft_eq,one_mul] using Nat.blt_eq.mp (List.all_eq_true.mp hr i (List.mem_range.mpr hi))
  have chain : (l.map offset).IsChain (· < ·) := of_decide_eq_true hc
  have hn : l.Nodup := List.Nodup.of_map offset (chain.pairwise.imp (fun h => ne_of_lt h))
  refine ⟨hn, fun q hq => of_decide_eq_true (List.all_eq_true.mp hs q hq), ?_⟩
  have db : dense b < 2^(16*42592) :=
    (toPacked b).trans_lt (packSum_lt _ _ _ hrow)
  have e := ((decompose b l hrow hn).symm.trans (eq_of_beq he)).trans (packSum_slot _ _ _ db).symm
  have hI := packSum_injective 16 42592 _ _
    (fun i _ => by split <;> first | exact slot_lt .. | decide)
    (fun i _ => slot_lt ..) e
  intro q hq
  have hq' : offset q ∉ l.toFinset.image offset :=
    fun e => by
      obtain ⟨r,hr,h⟩ := mem_image.mp e
      exact hq ((offset_inj h) ▸ List.mem_toFinset.mp hr)
  have v := hI (offset q) (offset_lt q)
  rw [if_neg hq',dense_position _ hrow] at v
  simp [keep,pos_eq,← v,h₀]

end T22.Moment.MarkCharge.Fast
