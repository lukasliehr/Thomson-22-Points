import T22.RefStrongTriple
import T22.RefValidate
import CAP.Core.PackedLinSound

noncomputable section
namespace T22.Labelled.Seal
open T22.Labelled.Kronecker Factory Fold

theorem total_congr {n : ℕ} {f h : ℕ → Entry} (e : ∀ i < n, f i = h i) :
    Entry.total f n = Entry.total h n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ Entry.plus (ih (fun i hi => e i (by omega))) (e n (by omega))

namespace Case
variable (g : Case)

def side (i j : Label) : ℕ := CAP.slot 400 (g.rowIndex.getD i.val 0) j.val

def Edge (i j a b : Label) : Prop :=
  tag g.q i j = tag g.q a b ∧ g.side i j = g.side a b ∧ g.side j i = g.side b a

def shareKey (i j k : Label) := lookup g.shareIndex (min i j) (max i j) k.val

def Matches (i j k a b c : Label) : Prop :=
  lookup g.squareIndex i j k.val = lookup g.squareIndex a b c.val ∧
  g.led.net i.val j.val k.val = g.led.net a.val b.val c.val ∧
  g.shareKey i j k = g.shareKey a b c ∧
  g.shareKey i k j = g.shareKey a c b ∧
  g.shareKey j k i = g.shareKey b c a ∧
  g.Edge i j a b ∧ g.Edge i k a c ∧ g.Edge j k b c

instance (i j a b : Label) : Decidable (g.Edge i j a b) := by unfold Edge; infer_instance
instance (i j k a b c : Label) : Decidable (g.Matches i j k a b c) := by unfold Matches; infer_instance

theorem flip {i j a b : Label} (h : g.Edge i j a b) : g.Edge j i b a :=
  ⟨(tag_swap g.q j i).trans (h.1.trans (tag_swap g.q a b)),h.2.2,h.2.1⟩

theorem side_eq {i j : Label} {k d : ℕ} (hk : k < 5) (hd : d < 5) :
    CAP.slot 16 (g.side i j) (k*5+d) = g.index i j k d :=
  have h : k*5+d < 25 := by omega
  by simpa only [index,side,Nat.add_assoc] using!
    CAP.slot_row 16 25 (g.rowIndex.getD i.val 0) j.val (k*5+d) h

theorem y_eq {i j a b : Label} (h : g.Edge i j a b) {k d : ℕ} (hk : k < 5) (hd : d < 5) :
    g.y i j k d = g.y a b k d :=
  by rw [y,y,← g.side_eq hk hd,← g.side_eq hk hd,h.2.1]

theorem root_copy (ho : g.orders ≤ 5) (hd : g.degree ≤ 4)
    {i j k a b c : Label} (hij : i ≠ j) (hik : i ≠ k) (hab : a ≠ b) (hac : a ≠ c)
    (e : g.Edge i j a b) (f : g.Edge i k a c) (u v w x y : Entry) :
    g.rooted i j k u v w x y = g.rooted a b c u v w x y :=
  total_congr fun l hl => congrArg (fun t => t.times (arc u v w l))
    (show g.bilinear i j k l x y = g.bilinear a b c l x y from
      by simp only [bilinear,count,if_neg hij,if_neg hik,if_neg hab,if_neg hac]
         exact total_congr fun m hm => total_congr fun n hn => by
           rw [gramTerm,gramTerm,g.y_eq e (show l < 5 by omega) (show m < 5 by omega),
             g.y_eq f (show l < 5 by omega) (show n < 5 by omega)])

theorem pass_copy (ho : g.orders ≤ 5) (hd : g.degree ≤ 4)
    {i j k a b c : Label} (h₁ : CAP.ThreePoint.Distinct3 i j k) (h₂ : CAP.ThreePoint.Distinct3 a b c)
    (h : g.Matches i j k a b c) : g.pass i j k = g.pass a b c :=
  let ⟨sq,tr,e₁,e₂,e₃,ij,ik,jk⟩ := h
  have e₁' : g.shareWord i j k = g.shareWord a b c := congrArg (pick g.shareWords) e₁
  have e₂' : g.shareWord i k j = g.shareWord a c b := congrArg (pick g.shareWords) e₂
  have e₃' : g.shareWord j k i = g.shareWord b c a := congrArg (pick g.shareWords) e₃
  by simp only [pass,difference,ij.1,ik.1,jk.1,lhs,sharesAt,e₁',e₂',e₃',tr,sq,
    g.root_copy ho hd h₁.1 h₁.2.1 h₂.1 h₂.2.1 ij ik,
    g.root_copy ho hd h₁.1.symm h₁.2.2 h₂.1.symm h₂.2.2 (g.flip ij) jk,
    g.root_copy ho hd h₁.2.1.symm h₁.2.2.symm h₂.2.1.symm h₂.2.2.symm
      (g.flip ik) (g.flip jk)]

end Case
end T22.Labelled.Seal
