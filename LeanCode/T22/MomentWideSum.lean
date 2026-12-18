import T22.MomentWideLow
import T22.MomentWideFacts
import T22.MomentMarkSum
import T22.RefMarkedQuick

/-! The ordinary profiles need the unconditional part of the four-label
proof only. Their classification and checks do not depend on any of the
last nine graph labels. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Moment.QuadCharge (Frame)
open scoped RealInnerProductSpace

def ordinary (q w : ℕ) (p : Panel4) : Bool :=
  decide (p.part.kind = .plain) && p.frames.all (Fits w q p.part.tags)

variable {q w : ℕ} {Y : Config}

theorem ordinary_paid {p : Panel4} (h : ordinary q w p)
    (hp : Charged p.part .full) (hs : Marked.Setup Y q w) :
    (p.tickets.map (readTicket w Y)).sum ≤ p.units / 2^52 := by
  obtain ⟨hk,hf⟩ := Bool.and_eq_true_iff.mp h
  have he := of_decide_eq_true hk
  have hb (r : Frame) (hr : r ∈ p.frames) :
      ((p.part.tickets r).map (readTicket w Y)).sum ≤ p.part.units / 2^52 := by
    have g := geometry hs (List.all_eq_true.mp hf r hr)
    simpa [Part4.tickets,he,readTicket,result,basicValue,vector,add_assoc] using hp g.full
  have aux (l : List Frame) (hl : ∀ r ∈ l, r ∈ p.frames) :
      ((l.flatMap p.part.tickets).map (readTicket w Y)).sum ≤
        l.length * ((p.part.units:ℝ)/2^52) := by
    induction l with
    | nil => simp
    | cons r l ih =>
      have h' := ih (fun a ha => hl _ (List.mem_cons_of_mem r ha))
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (add_le_add (hb r (hl r List.mem_cons_self)) h').trans_eq (by ring)
  exact (aux p.frames (fun _ e => e)).trans_eq (by simp [Panel4.units,mul_div_assoc])

theorem ordinary_total {l : List Panel4} {b : Bank} {p : Plan} {u : ℕ}
    (hp : ∀ f ∈ l, Charged f.part .full) (h : l.all (ordinary q w))
    (ht : Quick.checked b (l.flatMap Panel4.tickets) p) (hu : debit l = u)
    (hs : Marked.Setup Y q w) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) ≤ u / 2^52 := by
  rw [Quick.transfer b _ w Y ht,←hu]
  clear hu ht
  unfold debit
  induction l with
  | nil => simp
  | cons r l ih =>
    have ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp h
    have hb := ordinary_paid hr (hp _ List.mem_cons_self) hs
    have h' := ih (fun p e => hp _ (List.mem_cons_of_mem r e)) hl
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add hb h'

end T22.Moment.MarkCharge
