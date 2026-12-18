import T22.RefFold

noncomputable section
namespace T22.Labelled.Fold
open CAP.ThreePoint Unordered

def order (i j k : Label) : ℕ → Frame
  | 0 => (i,j,k)
  | 1 => (i,k,j)
  | 2 => (j,i,k)
  | 3 => (j,k,i)
  | 4 => (k,i,j)
  | _ => (k,j,i)

def path (i j k : Label) := Factory.lookup paths i j k.val
def key (i j k : Label) := path i j k / 8
def source (i j k : Label) := order i j k (path i j k % 8)

def SameFrame (f g : Frame) : Prop := Same f.1 f.2.1 f.2.2 g.1 g.2.1 g.2.2

def Valid (i j k : Label) : Prop :=
  key i j k < 887 ∧ SameFrame (source i j k) (rep (key i j k))

instance (i j k : Label) : Decidable (Valid i j k) := by unfold Valid SameFrame; infer_instance

theorem use_route {i j k : Label} (h : Valid i j k) (r : Run 0 887) :
    check (source i j k) = true :=
  have hr := r ⟨key i j k,h.1⟩
  (same_pass h.2).trans (by simpa only [verified,zero_add] using! hr)

theorem use_order {Y : Config} (ha : admissible Y) (hd : Reference.Domain Y)
    {i j k : Label} (h : Distinct3 i j k) (n : ℕ) :
    check (order i j k n) = true → good Y i j k :=
  let f := flip_first Y
  let g := flip_last Y
  match n with
  | 0 => Fast.sound ha hd h
  | 1 => fun e => g i k j (Fast.sound ha hd ⟨h.2.1,h.1,h.2.2.symm⟩ e)
  | 2 => fun e => f j i k (Fast.sound ha hd ⟨h.1.symm,h.2.2,h.2.1⟩ e)
  | 3 => fun e => f j i k (g j k i (Fast.sound ha hd ⟨h.2.2,h.1.symm,h.2.1.symm⟩ e))
  | 4 => fun e => g i k j (f k i j (Fast.sound ha hd ⟨h.2.1.symm,h.2.2.symm,h.1⟩ e))
  | _+5 => fun e => f j i k (g j k i (f k j i (Fast.sound ha hd
      ⟨h.2.2.symm,h.2.1.symm,h.1.symm⟩ e)))

theorem checked {i j k : Label} {Y : Config} (ha : admissible Y) (hd : Reference.Domain Y)
    (h : Distinct3 i j k) (ok : Valid i j k) (r : Run 0 887) : good Y i j k :=
  use_order ha hd h _ (use_route ok r)

end T22.Labelled.Fold
