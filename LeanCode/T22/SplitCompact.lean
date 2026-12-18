import T22.SplitTiny

noncomputable section
open T22.Rank.Labels CAP CAP.Enum
namespace T22.Split.Layers.Short
open T22.Split

variable {b : Flat} {q n : ℕ} {i : Vertex} {R : Ring} {p : Equiv.Perm Vertex}
variable {s r : ℕ}

theorem head_eq (h : Agrees R p) (hs : s < R.d) :
    (extend R p).order.fn (vertex s) = R.order.fn (vertex s) :=
  (eval_code p _ _).trans (h _ hs)

theorem degree_eq (p : Equiv.Perm Vertex) (R : Ring) : (extend R p).d = R.d := rfl

theorem active (p : Equiv.Perm Vertex) (R : Ring) :
    activeRow i n (extend R p) s r = activeRow i n R s r :=
  by simp only [activeRow,degree_eq,prefix_ext]

theorem fresh (p : Equiv.Perm Vertex) (R : Ring) :
    freshRow i (extend R p) s r = freshRow i R s r :=
  by simp only [freshRow,prefix_ext]

theorem actual (p : Equiv.Perm Vertex) (R : Ring) :
    activeRows q n i (extend R p) s r = activeRows q n i R s r :=
  by funext j; simp only [activeRows,splitRow,active,fresh]

theorem compare_eq (p : Equiv.Perm Vertex) (R : Ring) (w : Nat) :
    lookup b q n i (extend R p) s r w = lookup b q n i R s r w :=
  by simp only [lookup,pay_eq,compare,active,fresh]

theorem cost_eq (h : Agrees R p) (hs : s < R.d) (hr : r < R.d) :
    Gate.admit b q n i (extend R p) s r = Gate.admit b q n i R s r := by
  simp only [Gate.admit,Flat.branch,detect,tag_ext,payload_ext,actual,
    head_eq h hs,head_eq h hr,use_eq,compare_eq]

theorem scan_ok (h : Agrees R p) (ok : scan (Gate.admit b q n i R) R = true) :
    scan (Gate.admit b q n i (extend R p)) (extend R p) = true :=
  (allBelow_iff _ _).mpr fun r hr =>
    (allBelow_iff _ _).mpr fun s hs =>
      have hr' : r < R.d := hr
      have hs' : s < R.d := by change s < r-1 at hs; omega
      have check := (allBelow_iff _ _).mp ((allBelow_iff _ _).mp ok r hr') s hs
      by simpa only [cost_eq h hs' hr',legal,degree_eq] using check

def sweep (b : Flat) (q n : ℕ) (i : Vertex) (R : Ring) :=
  if Nat.beq R.d 0 then whole q i R.order.fwd
  else shorter q n i R && scan (Gate.admit b q n i R) R

theorem pick (hq : layout q = true) (hn : n < 22) (h : sweep b q n i R = true) :
    Gate.assigned b n q i :=
  if k : Nat.beq R.d 0 = true then
    Or.inl (whole_sound hq (show whole q i R.order.fwd = true from by simpa only [sweep,if_pos k] using h))
  else
    have ht : (shorter q n i R && scan (Gate.admit b q n i R) R) = true :=
      by simpa only [sweep,if_neg k] using h
    let ⟨s,t⟩ := Bool.and_eq_true_iff.mp ht
    let ⟨p,ag,hc,hp⟩ := shorter_sound hq hn s
    Or.inr ⟨_,hc,hp,scan_ok ag t⟩

end T22.Split.Layers.Short
#print axioms T22.Split.Layers.Short.pick
