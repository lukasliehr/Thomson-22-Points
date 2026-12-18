import T22.JetReceipt
import T22.PriceGridCore

/-! The edge-link shortcut applies to a conditional graph as well. The
paid input already certifies both labels. Counting the neighbors in the
same graph shows these are exactly the two faces of that edge. -/
noncomputable section
namespace T22.Price.Chart.Forest.JetGrid
open CAP CAP.Enum Batch Strong Rank.Labels Finset
open Tri (Weight Vec)
open T22.Price.Chart.Affine (count)
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000
set_option Elab.async false

def guarded (w : Bool) (A B C : Interval) (g : Weight) (x y z : ℕ) :=
  Rapid.small g && frcN (Jet.board w g x y z) fun v =>
    frcN (pad w A B C v) fun u => Focus.seek w g x y z u 10 0 (count w)

def attempt (L : Limits) (d : Detail) (i j k : Vertex) (w : Bool) (x y z : ℕ) :=
  !free L j k w || !free L k i false || !free L i j false ||
    guarded w (slice L j k w false) (slice L k i false w) (slice L i j false w)
      (Jet.weight d i j k w) x y z

def group (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :=
  let A := Jet.weight d i j k false
  let a := Nat.beq (Speed.degree q i) 4
  let b := Nat.beq (Speed.degree q j) 4
  let c := Nat.beq (Speed.degree q k) 4
  frcN (Rapid.scalarN A.a) fun x =>
    frcN (Rapid.scalarN A.b) fun y =>
      frcN (Rapid.scalarN A.c) fun z =>
        attempt L d i j k false x y z &&
        (b || c || attempt L d i j k true x y z) &&
        (a || c || attempt L d j i k true y x z) &&
        (a || b || attempt L d k i j true z x y)

def here (q : ℕ) (L : Limits) (d : Detail) (i j k : Vertex) :=
  !Nat.blt j.val k.val || group q L d i j k

def grouped (q : ℕ) (L : Limits) (d : Detail) (i j : Vertex) :=
  if edge q i j then
    rangeOK L i j && (!Nat.blt i.val j.val ||
      (Nat.beq (Fast.hits q i j) 2 && here q L d i j (d.input.atFst i j) &&
        here q L d i j (d.input.atSnd i j)))
  else true

def test (q : ℕ) (L : Limits) (d : Detail) (a b : ℕ) :=
  allBelow (fun t => allV (grouped q L d (vertex (a+t)))) (b-a)

def Passed (q : ℕ) (L : Limits) (d : Detail) (a b : ℕ) :=
  ∀ j, a ≤ j → j < b → allV (grouped q L d (vertex j)) = true

variable {q a b c addr : ℕ} {L : Limits} {d : Detail} {i j k : Vertex}

theorem group_eq (hm : Fast.Marked q d) (e : face q i j k = true) :
    group q L d i j k = Group.group q L d i j k := by
  simp only [group,Group.group,attempt,Group.attempt,guarded,Group.guarded,
    Jet.board_eq,Jet.weight_eq,Fast.weight_eq hm e,Fast.weight_eq hm (reverse_face e),
    Fast.weight_eq hm ((cyclic_face q k i j).trans e)]

theorem pair (t : allPairs (grouped q L d) = true) (lt : i < j) (e : edge q i j = true) :
    Fast.hits q i j = 2 ∧ here q L d i j (d.input.atFst i j) = true ∧
      here q L d i j (d.input.atSnd i j) = true :=
  have h := allPairs_sound t i j
  have x : rangeOK L i j = true ∧
      (Fast.hits q i j = 2 ∧ here q L d i j (d.input.atFst i j) = true ∧
        here q L d i j (d.input.atSnd i j) = true) :=
    by simpa only [grouped,e,if_true,Nat.blt_eq.mpr (show i.val < j.val from lt),
         Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq,and_assoc] using h
  x.2

theorem marked (p : Outer.valid q L d.input = true) (t : allPairs (grouped q L d) = true) :
    Fast.Marked q d :=
  fun i j lt e =>
    let ⟨le,ha,hb,_⟩ := Outer.corners p i j lt e
    have hs := (pair t lt e).1
    have sub : ({d.input.atFst i j,d.input.atSnd i j} : Finset Vertex) ⊆
        univ.filter (fun k => face q i j k = true) :=
      insert_subset (mem_filter.mpr ⟨mem_univ _,ha⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_univ _,hb⟩))
    have he : univ.filter (fun k => face q i j k = true) =
        Rank.neighbors q i ∩ Rank.neighbors q j :=
      Finset.ext fun k => by simp [face,e,Rank.neighbors]
    have hb : (Rank.neighbors q i ∩ Rank.neighbors q j).card = 2 :=
      by simpa only [Fast.hits,Quick.neighbors,Rank.Direct.Wide.neigh_eq (Outer.graph p),
           Rank.Direct.Fast.common_eq',Rank.common_card] using hs
    ⟨le,(eq_of_subset_of_card_le sub (by simp [he,hb,le.ne])).symm⟩

theorem transfer (t : allPairs (grouped q L d) = true) (hm : Fast.Marked q d)
    (lt : i < j) (gt : j < k) (hf : face q i j k = true) :
    Group.group q L d i j k = true :=
  have hh := (pair t lt (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hf).1).1).2
  have hr : here q L d i j k = true := (Fast.corners hm lt hf).elim
    (fun h => h.symm ▸ hh.1) (fun h => h.symm ▸ hh.2)
  (group_eq (L := L) hm hf).symm.trans (((Bool.or_eq_true _ _).mp hr).resolve_left
    (fun h => Bool.false_ne_true (((Bool.not_eq_true' _).mp h).symm.trans (Nat.blt_eq.mpr gt))))

theorem pair_ok (t : allPairs (grouped q L d) = true) (hm : Fast.Marked q d)
    (i j : Vertex) : Group.grouped q L d i j = true :=
  have h := allPairs_sound t i j
  if a : edge q i j = true then
    have ran : rangeOK L i j = true :=
      (Bool.and_eq_true_iff.mp (by simpa only [grouped,a,if_true] using h)).1
    have inRange : (!Nat.blt i.val j.val || allV fun k =>
        !Nat.blt j.val k.val || !face q i j k || Group.group q L d i j k) = true :=
      (Bool.or_eq_true _ _).mpr <| if b : i < j then
        .inr (Group.allv fun k => (Bool.or_eq_true _ _).mpr <|
          if c : j < k then if e : face q i j k = true then .inr (transfer t hm b c e)
            else .inl ((Bool.or_eq_true _ _).mpr <| .inr <|
              (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr e))
          else .inl ((Bool.or_eq_true _ _).mpr <| .inl <|
            (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun z => c (Nat.blt_eq.mp z))))
      else .inl ((Bool.not_eq_true' _).mpr (Bool.eq_false_iff.mpr fun z => b (Nat.blt_eq.mp z)))
    by simpa only [Group.grouped,a,if_true,ran,Bool.true_and] using inRange
  else by simp [Group.grouped,a]

theorem prove (e : test q L d a b = true) : Passed q L d a b :=
  fun j h t => have g := (allBelow_iff _ _).mp e (j-a) (by omega)
               by simpa only [Nat.add_sub_of_le h] using g

theorem join (l : Passed q L d a b) (r : Passed q L d b c) : Passed q L d a c :=
  fun j lo hi => if e : j < b then l j lo e else r j (le_of_not_gt e) hi

theorem complete (p : paid q L d addr = true) (e : Passed q L d 0 22) :
    Done q L d 0 22 :=
  have t : allPairs (grouped q L d) = true :=
    (allBelow_iff _ _).mpr fun n hn => e n (Nat.zero_le _) hn
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p).1).1).2
  Group.complete (fun j _ _ => Group.allv (pair_ok t (marked hp t) (vertex j)))

end T22.Price.Chart.Forest.JetGrid
#print axioms T22.Price.Chart.Forest.JetGrid.complete
