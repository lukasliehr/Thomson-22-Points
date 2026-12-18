import T22.RefFinal
import T22.RefRouteData

noncomputable section
namespace T22.Labelled.Fold

abbrev Frame := Label × Label × Label

def decode (n : ℕ) : Frame :=
  (Fin.ofNat 22 (n / 484), Fin.ofNat 22 (n / 22), Fin.ofNat 22 n)

def rep (n : ℕ) := decode (CAP.slot 16 keys n)

def check (f : Frame) : Bool := Fast.pass f.1 f.2.1 f.2.2

def verified (n : ℕ) : Prop := check (rep n) = true

instance (n : ℕ) : Decidable (verified n) := by unfold verified; infer_instance

def Run (lo len : ℕ) := ∀ k : Fin len, verified (lo + k.val)

theorem Run.append {lo m n : ℕ} (h : Run lo m) (g : Run (lo+m) n) : Run lo (m+n) :=
  fun k => if e : k.val < m then h ⟨k,e⟩
    else have he : lo + m + (k.val - m) = lo + k.val := by omega
         he ▸ g ⟨k.val-m,by omega⟩

end T22.Labelled.Fold
