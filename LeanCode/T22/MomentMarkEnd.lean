import T22.MomentMarkSum
import T22.MomentMarkLow

/-! A common assembly for full-column and compressed certificates. -/
noncomputable section
namespace T22.Moment.MarkCharge
open T22.Endgame T22.Census
open T22.Moment.QuadCharge (Frame)
open scoped RealInnerProductSpace

variable {w : ℕ} {s : Row} {Y : Config} {c : Condition}

theorem done_original {f : Part4} (h : Valid f) : Done f := by
  unfold Done
  unfold Valid at h
  cases e : f.kind <;> rw [e] at h
  · exact fun g => pass_bound g h
  · exact ⟨fun g => pass_bound g h.1,fun g => pass_bound g h.2⟩
  · exact fun g => pass_bound g h

theorem ticket_paid {p : Panel4} (h : p.checked s c w)
    (hp : Done p.part) (hs : Marked.Setup Y (graph s) w)
    (hc : Holds (marking s.mesh Y) c) {r : Frame} (hr : r ∈ p.frames) :
    ((p.part.tickets r).map (readTicket w Y)).sum ≤ p.part.units / 2^52 := by
  obtain ⟨hf,hk⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h r hr)
  have hg := geometry hs hf
  have hb : basicValue (vector w Y r) p.part.terms =
      (([((r.i,r.j,r.k),false,p.part.terms.a), ((r.i,r.j,r.l),false,p.part.terms.b),
        ((r.i,r.k,r.l),false,p.part.terms.c), ((r.j,r.k,r.l),false,p.part.terms.d)] : List Ticket).map
        (readTicket w Y)).sum := by
    simp [basicValue,vector,readTicket,add_assoc]
  unfold Done at hp
  rw [Part4.tickets,List.map_append,List.sum_append,←hb]
  cases e : p.part.kind <;> rw [e] at hp
  · simpa [result,e] using hp hg.full
  · by_cases weak : ⟪Y r.i,Y r.j⟫ < 0.475
    · have hh := hp.2 (hg.weak weak)
      simpa [result,e,readTicket,weak.not_ge,weakValue,vector] using hh
    · have he := le_of_not_gt weak
      simpa [result,e,readTicket,he] using hp.1 (hg.contact he)
  · have hi := Interval.isInserted hc (p := (Interval.read w r.i r.j).high)
      (i:=r.i) (j:=r.j) (by simpa [e] using hk)
    simpa [result,e] using hp (hg.weak hi)


theorem panel_paid {p : Panel4} (h : p.checked s c w)
    (hp : Done p.part) (hs : Marked.Setup Y (graph s) w)
    (hc : Holds (marking s.mesh Y) c) :
    (p.tickets.map (readTicket w Y)).sum ≤ p.units / 2^52 := by
  have aux (l : List Frame) (hl : ∀ r ∈ l, r ∈ p.frames) :
      ((l.flatMap p.part.tickets).map (readTicket w Y)).sum ≤
        l.length * ((p.part.units:ℝ)/2^52) := by
    induction l with
    | nil => simp
    | cons r l ih =>
      have hb := ticket_paid h hp hs hc (hl r List.mem_cons_self)
      have h' := ih (fun a ha => hl _ (List.mem_cons_of_mem r ha))
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact (add_le_add hb h').trans_eq (by ring)
  exact (aux p.frames (fun _ e => e)).trans_eq (by simp [Panel4.units,mul_div_assoc])


theorem sum_paid {l : List Panel4} (h : l.all (Panel4.checked s c w))
    (hp : ∀ p ∈ l, Done p.part) (hs : Marked.Setup Y (graph s) w)
    (hc : Holds (marking s.mesh Y) c) :
    ((l.flatMap Panel4.tickets).map (readTicket w Y)).sum ≤ debit l / 2^52 := by
  unfold debit
  induction l with
  | nil => simp
  | cons r l ih =>
    have ⟨hr,hl⟩ := Bool.and_eq_true_iff.mp h
    have hb := panel_paid hr (hp _ List.mem_cons_self) hs hc
    have h' := ih hl (fun p e => hp _ (List.mem_cons_of_mem r e))
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    exact add_le_add hb h'

theorem total_paid {l : List Panel4} {b : Bank} {p : Plan} {u : ℕ}
    (hp : ∀ f ∈ l, Done f.part) (h : l.all (Panel4.checked s c w))
    (ht : checked b (l.flatMap Panel4.tickets) p) (hu : debit l = u)
    (hs : Marked.Setup Y (graph s) w) (hc : Holds (marking s.mesh Y) c) :
    (∑ i, ∑ j, ∑ k, Q b w Y i j k) ≤ u / 2^52 :=
  by rw [transfer b _ w Y ht,←hu]; exact sum_paid h hp hs hc

end T22.Moment.MarkCharge
