import T22.RefStrongFold

noncomputable section
namespace T22.Labelled.Seal
open T22.Labelled.Fold CAP.ThreePoint

structure Route where
  keys : ℕ
  paths : List ℕ
  count : ℕ

namespace Route
variable (r : Route)

def index (i j k : Label) := Factory.lookup r.paths i j k.val
def source (i j k : Label) := Fold.order i j k (r.index i j k % 8)
def rep (n : ℕ) := Fold.decode (CAP.slot 16 r.keys n)

def same (g : Case) (a b : Frame) : Prop :=
  Distinct3 b.1 b.2.1 b.2.2 ∧ g.Matches a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2

def Valid (g : Case) (i j k : Label) : Prop :=
  r.index i j k / 8 < r.count ∧ same g (r.source i j k) (r.rep (r.index i j k / 8))

instance (g : Case) (i j k : Label) : Decidable (r.Valid g i j k) :=
  by unfold Valid same; infer_instance

def Run (g : Case) (lo len : ℕ) : Prop :=
  ∀ i : Fin len, let a := r.rep (lo + i.val)
                g.pass a.1 a.2.1 a.2.2 = true

theorem Run.append {t : Route} {g : Case} {lo m n : ℕ} (h : t.Run g lo m) (u : t.Run g (lo+m) n) :
    t.Run g lo (m+n) :=
  fun k => if e : k.val < m then h ⟨k,e⟩
    else have he : lo + m + (k.val-m) = lo + k.val := by omega
         he ▸ u ⟨k.val-m,by omega⟩

theorem reuse {g : Case} (ho : g.orders ≤ 5) (hd : g.degree ≤ 4)
    {i j k : Label} (h : r.Valid g i j k) (ok : r.Run g 0 r.count)
    (he : let f := r.source i j k
          Distinct3 f.1 f.2.1 f.2.2) :
    let f := r.source i j k
    g.pass f.1 f.2.1 f.2.2 = true :=
  have hu := ok ⟨r.index i j k / 8,h.1⟩
  (g.pass_copy ho hd he h.2.1 h.2.2).trans (by simpa only [Nat.zero_add] using! hu)

end Route
end T22.Labelled.Seal
