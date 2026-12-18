import T22.SplitCompact

noncomputable section
open T22.Rank.Labels CAP CAP.Enum
namespace T22.Split.Layers.Short
open T22.Split

variable {b : Flat} {q n : ℕ} {i : Vertex} {R : Ring}
def track (b : Flat) (n q z : ℕ) :=
  use q fun g =>
  if Nat.blt z 22 then Gate.over (parent g) z
  else allBelow (fun j => use (Nat.shiftRight z (slot 16 z j)) fun u =>
      sweep b g n (vertex j) (packetRing u)) n

theorem opens {z : ℕ} (hq : layout q = true) (hn : n < 22) (lim : Limited (edge q))
    (h : track b n q z = true) : Opens n q (fun g => g ∈ b.list) :=
  if low : Nat.blt z 22 = true then
    have t : Gate.over (parent q) z = true := by simpa only [track,use_eq,if_pos low] using h
    False.elim (Gate.over_sound t ((parent_eq hq).symm ▸ lim))
  else
    have all : ∀ i : Vertex, i.val < n → Gate.assigned b n q i :=
      fun i hi =>
        have hv := (allBelow_iff _ _).mp (show allBelow (fun j =>
          sweep b q n (vertex j) (packetRing (Nat.shiftRight z (slot 16 z j)))) n = true from
            by simpa only [track,use_eq,if_neg low] using h) i.val hi
        have e : vertex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
        pick hq hn (show sweep b q n i (packetRing (Nat.shiftRight z (slot 16 z i.val))) = true from
          by simpa only [e] using hv)
    ⟨fun j hj => (all j hj).active, fun j hj live =>
      let ⟨R,hc,hp,check⟩ := (all j hj).resolve_left live
      ⟨R,hc,fun _ _ hs hr ne best cap =>
        let ⟨g,hg,e⟩ := Gate.skip hq hn hj hc hp hs hr best cap (scan_sound check hs hr ne)
        ⟨g,e,hg⟩⟩⟩

def test (a b : Flat) (n : ℕ) : ℕ → ℕ → List Nat → Bool
  | j,h,[] => Nat.beq j h
  | j,h,z::l => track b n (a.row j) z && test a b n (Nat.succ j) h l

variable {a : Flat} {lo hi mid : ℕ}

theorem check {xs} (hn : n < 22) (ok : test a b n lo hi xs = true) : Gate.Slice a b n lo hi := by
  induction xs generalizing lo with
  | nil =>
    have e : lo = hi := Nat.beq_eq.mp ok
    exact fun _ _ _ => False.elim (by omega)
  | cons z l ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    exact fun j jl ju => if e : lo = j then
      e ▸ (fun lim => opens (decorated_layout (a.key lo)) hn lim h)
      else ih t j (by omega) ju


end T22.Split.Layers.Short
#print axioms T22.Split.Layers.Short.check
