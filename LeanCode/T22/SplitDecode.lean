import T22.SplitSwitch

/-! Packed split checker adapted from Thomson17-Verify.T17.MapLayers and
the split and mask proofs. This version has 22 labels, 234 graph6 bits,
110-bit vertex-order witnesses and 22-bit link prefix masks. -/
noncomputable section
open CAP CAP.Enum T22.Rank.Labels
namespace T22.Split.Layers

def plain (g : Graph) := g % 2^234

theorem upper_test (g i j : ℕ) :
    upper g i j = g.testBit (233 - (i + j * (j-1)/2)) := by
  let k := 233 - (i + j*(j-1)/2)
  change Nat.beq (1 &&& (g >>> k)) 1 = g.testBit k
  apply Bool.eq_iff_iff.mpr
  simp [Nat.one_and_eq_mod_two,Nat.beq_eq,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]

theorem plain_edge (g : Graph) (i j : Vertex) : edge (plain g) i j = edge g i j := by
  have e (a b : ℕ) : upper (plain g) a b = upper g a b := by
    rw [upper_test,upper_test,plain,Nat.testBit_mod_two_pow,
      decide_eq_true (show 233 - (a + b*(b-1)/2) < 234 by omega),Bool.true_and]
  simp only [edge,e]

namespace Decode
def switches6 : List (ℕ × ℕ) := [
  (1,0x44444555555555555555555555555555555555555555555555555555555555544501501540055400555000155500015554000055554000055555000000),
  (2,0x233332011330133002203311113333330111333300002222033331111113333311021323202211001000223111322232220222211110000111111202030),
  (4,0x107040d0c040d0f03080a080906060b03070505050d0d0f0d01010606060f0f090f05030e020500010303000a0a04010104050c01010206050c03000809),
  (8,0xdc00be008f0046004000b70066006c00cc00da00da00df00df00df00ff00ff0037003900ea003c0049005400ae00200031002800db0011006000040035),
  (16,0x1000053bf000015260000ef020000f7740000fe7f000033dd0000339100003381000090b90000afb000006c6c0000985a0000de6000007b8c00004995),
  (32,0xf43a17d4000000001c7dffd400000000fc355edf00000000fcfffbd7000000000bc5e84f00000000fa044fa7000000007096a0b300000000b6422c65),
  (64,0xa14559cc1f688a230000000000000000117511ec1f2d162100000000000000001234f5e0ff9d06ff000000000000000075aa4db9468f2ade),
  (128,0x543a16e403857429ac005e10e8420009000000000000000000000000000000006dcf4beff8327306738fbc566f98ffff),
  (256,0xa14549181c688a0252baa1e70395fdf6543a060000856008a000100008400001),
  (128,0x454f07081ca86208528ab0030a90e9d70000000000000000000000000000000000000000000000000000000000000000),
  (64,0x2174d9aa1c2d1209000000000000000002bfb0cc172c40750000000000000000b43ab28108cc60f100000000000000000000000000000000),
  (32,0xf43bdbc6000000001000c80a00000000024a8520000000006c0556df00000000898000aa00000000a41f4450000000003d08030d0000000000000000),
  (16,0x1000033810000134000001702000024000000bc46000064100000c9940000a512000015180000b464000017080000440a0000fd380000e8e200000000),
  (8,0xd40000009000b000d100db00b200370080004d000900d000f2006000600058004c00be008000460091004600a70004001b008f003600b2004100980000),
  (4,0x106000000000001000006040601010805050705050b030b06060709000a0604040c0c0800010b000508000f010307030a040a0a020d0009040908080000),
  (2,0x200000021111121111320000100000300003000011322201000223111322113122000110002130032300112132010102212313232331212201010011110),
  (1,0x55555455555400000400004555544555544000044000445554445554440004440044455444455444400444404444544444544444000000)]

def mix : List (ℕ × ℕ) → ℕ → ℕ
  | [],x => x
  | (d,m)::l,x => mix l (swapWord x d m)

def routeIndex : List (ℕ × ℕ) → ℕ → ℕ
  | [],j => j
  | (d,m)::l,j => peer d m (routeIndex l j)

def isolated (e : ℕ × ℕ) := Nat.beq (Nat.land e.2 (Nat.shiftLeft e.2 e.1)) 0

theorem mix_sound (l : List (ℕ × ℕ)) (ok : allList isolated l = true) (x j : ℕ) :
    (mix l x).testBit j = x.testBit (routeIndex l j) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨d,m⟩ := e
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    have ne : m &&& (m <<< d) = 0 := Nat.eq_of_beq_eq_true head
    let i := routeIndex l j
    rw [mix,ih tail,routeIndex]
    change (swapWord x d m).testBit i = x.testBit (peer d m i)
    rw [peer]
    split_ifs with h k
    · refine swap_forward h (fun t => ?_)
      have z := congrArg (fun z : ℕ => z.testBit i) ne
      simpa [Nat.testBit_and,Nat.testBit_shiftLeft,h,t] using z
    · exact swap_back (Bool.eq_false_iff.mpr h) k.1 k.2
    · exact swap_idle (Bool.eq_false_iff.mpr h)
        (fun t => Bool.eq_false_iff.mpr fun f => k ⟨t,f⟩)

def loc (i j : Vertex) := 233 - (i.val + j.val*(j.val-1)/2)
def origin (i j : Vertex) :=
  if Nat.blt i.val j.val then loc i j
  else if Nat.blt j.val i.val then 234 + loc j i else 468 + i.val

set_option maxHeartbeats 6000000 in
theorem certified : allList isolated switches6 = true ∧
    allPairs (fun i j => Nat.beq (routeIndex switches6 (22*i.val+j.val)) (origin i j)) = true :=
  by decide +kernel

def copies (g : Graph) := Nat.lor (plain g) (Nat.shiftLeft (plain g) 234)
def decode (g : Graph) := mix switches6 (copies g)
def valid (g : Graph) := Nat.beq (matrix g) (decode g)

theorem origin_bit (g : Graph) (i j : Vertex) :
    (copies g).testBit (origin i j) = edge g i j := by
  change ((g % 2^234) ||| ((g % 2^234) <<< 234)).testBit _ = _
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  unfold edge origin
  split_ifs with h k
  · have l : loc i j < 234 := by unfold loc;omega
    rw [decide_eq_true l,decide_eq_false (not_le.mpr l),Bool.true_and,Bool.false_and,
      Bool.or_false,upper_test]; rfl
  · have l : loc j i < 234 := by unfold loc;omega
    rw [decide_eq_false (show ¬234 + loc j i < 234 by omega),
      decide_eq_true (show 234 + loc j i ≥ 234 by omega),Nat.add_sub_cancel_left,decide_eq_true l,
      k,Bool.false_and,Bool.true_and,Bool.true_and,Bool.false_or,Bool.true_and,upper_test];rfl
  · rw [decide_eq_false (show ¬468 + i.val < 234 by omega),
      decide_eq_false (show ¬468 + i.val - 234 < 234 by omega)]
    simp [Bool.eq_false_iff.mpr k]

theorem sound {g : Graph} (h : valid g = true) : layout g = true := by
  have t (i j : Vertex) : (matrix g).testBit (22*i.val+j.val) = edge g i j := by
    rw [Nat.eq_of_beq_eq_true h,decode,mix_sound switches6 certified.1,
      Nat.eq_of_beq_eq_true (allPairs_sound certified.2 i j),origin_bit]
  unfold layout allPairs allV
  refine (allBelow_iff _ _).mpr (fun i _ => (allBelow_iff _ _).mpr fun j _ => ?_)
  apply beq_iff_eq.mpr
  rw [← t,slot_eq,Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.mpr (by simp [Nat.beq_eq])

end Decode

end T22.Split.Layers
