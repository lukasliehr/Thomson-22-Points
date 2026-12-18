import T22.SplitFivePage
import CAP.Core.Force
/-! A single mask checks all canonical switching tickets. The original
criterion remains available for noncanonical legal choices. Each fixed
shuffle is written out so that all bit positions reduce to literals. -/
noncomputable section
namespace T22.Split.Sym
open CAP CAP.Enum Rank.Labels Layers
open Layers.Short (shorter)

def sig : ℕ := 0x155555199998c3c3c001fe0003f0007f8c3c3c6666755555

def safe (p : Nat) : Bool :=
  Nat.beq (Nat.land p sig) p || passes switches p

def skip (x d m : Nat) :=
  if Nat.beq m 0 then x else stage x d m

def apply9 (p x : Nat) : Nat :=
  frcN (skip x 1 (slot 21 p 0)) fun x =>
  frcN (skip x 2 (slot 21 p 1)) fun x =>
  frcN (skip x 4 (slot 21 p 2)) fun x =>
  frcN (skip x 8 (slot 21 p 3)) fun x =>
  frcN (skip x 16 (slot 21 p 4)) fun x =>
  frcN (skip x 8 (slot 21 p 5)) fun x =>
  frcN (skip x 4 (slot 21 p 6)) fun x =>
  frcN (skip x 2 (slot 21 p 7)) fun x =>
  frcN (skip x 1 (slot 21 p 8)) fun x =>
  x

def unpack (g : ℕ) :=
  frcN (Decode.copies g) fun x =>
  frcN (swapWord x 1 0x44444555555555555555555555555555555555555555555555555555555555544501501540055400555000155500015554000055554000055555000000) fun x =>
  frcN (swapWord x 2 0x233332011330133002203311113333330111333300002222033331111113333311021323202211001000223111322232220222211110000111111202030) fun x =>
  frcN (swapWord x 4 0x107040d0c040d0f03080a080906060b03070505050d0d0f0d01010606060f0f090f05030e020500010303000a0a04010104050c01010206050c03000809) fun x =>
  frcN (swapWord x 8 0xdc00be008f0046004000b70066006c00cc00da00da00df00df00df00ff00ff0037003900ea003c0049005400ae00200031002800db0011006000040035) fun x =>
  frcN (swapWord x 16 0x1000053bf000015260000ef020000f7740000fe7f000033dd0000339100003381000090b90000afb000006c6c0000985a0000de6000007b8c00004995) fun x =>
  frcN (swapWord x 32 0xf43a17d4000000001c7dffd400000000fc355edf00000000fcfffbd7000000000bc5e84f00000000fa044fa7000000007096a0b300000000b6422c65) fun x =>
  frcN (swapWord x 64 0xa14559cc1f688a230000000000000000117511ec1f2d162100000000000000001234f5e0ff9d06ff000000000000000075aa4db9468f2ade) fun x =>
  frcN (swapWord x 128 0x543a16e403857429ac005e10e8420009000000000000000000000000000000006dcf4beff8327306738fbc566f98ffff) fun x =>
  frcN (swapWord x 256 0xa14549181c688a0252baa1e70395fdf6543a060000856008a000100008400001) fun x =>
  frcN (swapWord x 128 0x454f07081ca86208528ab0030a90e9d70000000000000000000000000000000000000000000000000000000000000000) fun x =>
  frcN (swapWord x 64 0x2174d9aa1c2d1209000000000000000002bfb0cc172c40750000000000000000b43ab28108cc60f100000000000000000000000000000000) fun x =>
  frcN (swapWord x 32 0xf43bdbc6000000001000c80a00000000024a8520000000006c0556df00000000898000aa00000000a41f4450000000003d08030d0000000000000000) fun x =>
  frcN (swapWord x 16 0x1000033810000134000001702000024000000bc46000064100000c9940000a512000015180000b464000017080000440a0000fd380000e8e200000000) fun x =>
  frcN (swapWord x 8 0xd40000009000b000d100db00b200370080004d000900d000f2006000600058004c00be008000460091004600a70004001b008f003600b2004100980000) fun x =>
  frcN (swapWord x 4 0x106000000000001000006040601010805050705050b030b06060709000a0604040c0c0800010b000508000f010307030a040a0a020d0009040908080000) fun x =>
  frcN (swapWord x 2 0x200000021111121111320000100000300003000011322201000223111322113122000110002130032300112132010102212313232331212201010011110) fun x =>
  frcN (swapWord x 1 0x55555455555400000400004555544555544000044000445554445554440004440044455444455444400444404444544444544444000000) fun x =>
  x

theorem forced {α : Type} (x : Nat) (f : Nat → α) : frcN x f = f x := rfl

theorem shift_and (x y d : Nat) : ((x &&& y) <<< d) = (x <<< d) &&& (y <<< d) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftLeft,Nat.testBit_and]
  cases decide (i ≥ d) <;> simp

theorem valid_cut {x d : ℕ} (h : validMask d x = true) (y : ℕ) :
    validMask d (x &&& y) = true := by
  have hz := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2
  change (x <<< d) &&& x = 0 at hz
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Nat.blt_eq.mpr
    change (x &&& y) <<< d < _
    rw [shift_and]
    exact Nat.and_le_left.trans_lt (Nat.blt_eq.mp (Bool.and_eq_true_iff.mp h).1)
  · apply Nat.beq_eq.mpr
    change ((x &&& y) <<< d) &&& (x &&& y) = 0
    rw [shift_and]
    have e : ∀ m n p q : ℕ, (m &&& n) &&& (p &&& q) = (m &&& p) &&& (n &&& q) :=
      fun m n p q => by rw [Nat.and_assoc,Nat.and_comm n,Nat.and_assoc,← Nat.and_assoc m p,Nat.and_comm n q]
    rw [e,hz,Nat.zero_and]

theorem passes_cut (l : List ℕ) {x : ℕ} (hx : passes l x = true) (y : ℕ) :
    passes l (x &&& y) = true := by
  induction l generalizing x y with
  | nil => rfl
  | cons d l ih =>
    rw [passes] at hx ⊢
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hx
    apply Bool.and_eq_true_iff.mpr
    constructor
    · rw [Nat.land_eq,← Nat.and_assoc]
      exact valid_cut ha y
    · have e : (x &&& y) >>> 21 = (x >>> 21) &&& (y >>> 21) :=
        by simp only [Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow]
      change passes l ((x &&& y) >>> 21) = true
      rw [e]
      exact ih hb _

theorem safe_eq (p : ℕ) : safe p = passes switches p := by
  unfold safe
  cases h : Nat.beq (Nat.land p sig) p
  · rfl
  · have ha := passes_cut switches (x := sig) (by decide +kernel) p
    rw [Nat.and_comm,show p &&& sig = p from Nat.beq_eq.mp h] at ha
    rw [ha]
    rfl

theorem skip_eq (x d m : ℕ) : skip x d m = stage x d m := by
  unfold skip
  by_cases e : Nat.beq m 0 = true
  · rw [if_pos e,Nat.beq_eq.mp e]
    simp [stage,swapWord,stretch]
  · rw [if_neg e]

theorem apply9_eq (p x : ℕ) : apply9 p x = route switches p x := by
  simp only [apply9,forced,skip_eq,switches,route]
  have h (j : Nat) : slot 21 p j = Nat.land 2097151 (p >>> (21*j)) := Nat.and_comm _ _
  simp only [h,Nat.shiftRight_eq,← Nat.shiftRight_add,Nat.mul_zero,Nat.shiftRight_zero]

theorem unpack_eq (g : Graph) : unpack g = Decode.decode g := by
  simp only [unpack,forced,Decode.decode,Decode.switches6,Decode.mix]

theorem matrix_eq (g : Graph) : unpack g = matrix (decorate g) := by
  have c := (ready_eq _).symm.trans (Flat.decorated_ready g)
  rw [unpack_eq]
  have a : matrix (decorate g) = Decode.decode (decorate g) := Nat.beq_eq.mp c
  rw [a]
  simp only [Decode.decode,Decode.copies,plain_decorate]

end T22.Split.Sym
