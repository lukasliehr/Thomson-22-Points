import T22.PriceSideRef
import T22.PriceOrbit

/-! The reference action in the actual graph-six labels. The multiplication
table certifies closure, and the inverse table certifies both translations.
No symmetry of a configuration is assumed. -/

noncomputable section
namespace T22.WeakOrbit
open Census Rank.Labels Price.Stages
abbrev L := Fin 22
abbrev G := Fin 24
abbrev Edge := L × L
abbrev Tri := L × L × L

def action (g : G) (i : L) := vertex (CAP.slot 5 0x1062098ac5a9283b9b39460fa540530443231ae3a12a5ce8f84655004c520c483b9ac5a9307d2728d402190a60a12a5b1ae3c2329d1f54a86244232590013beb3614cea35221aa30404045caaf398ac9d1cd4c60810d52abce101173a38c56352884543104efac964019d49b0ad3b8c1441f4694024c6b36106a92cef82026752b1488056ce4a1918b384ce7c102015b4ac5232327252ce883dc608931ad1a500d529b08b6b8c564e8f384045cab04086a8a5a533a93610013beb258c48845496d26c299cfac964004f08a862425ac9d1c629172abce100d51820495a86464e51488056d2b0404ce79d641aa53614024c6b46982883dc75ca6c20d51ad1a5009307b8c141d6c9c943215b4ac522019cf82027abe1194e8e3a12a5b1a608864282b183e93929283b9ac58c4131480aca747c22a5b1ae3a123214c1102b49ca307b9ac5a928398a418820 (22*g.val+i.val))
def comp (g h : G) := Fin.ofNat 24 (CAP.slot 5 0x10c015216931c85942716b1eea56d7080624292b214c784a33635cfad2f6004434ad0a290e68ce1273d8db5e95188205a548398a49c6507b9acbdab464088686a59500930eee50ad13adf3744a9782c49dc2838a8c58eb0329b26c8ca60a878546b202cf406f32a5d17cceb70ee68d84a286ad48292221904120c0b4b502654199d712a3659e6f51a4d130f41ae15011f60a2774962e4962e03c960a27711d941ae1551a4d59e6f1b8d712a36095b5026544120c221902d42d4829275c668d84a7cceb2a5d12580f406f3650478546b6c8ca329b23d04c58eb07d8049dc28744a93adf335c6e50ad16d425950096408883104a95a1a4920bb8c3b45429bd678b925b11e0bcd01a30e2ac1639354693546a1d82ac163b3c80bcd018b9259bd67b99c3b4542ab4a1a492083104b5e958c27273d8d4a16a290e600443ad2f684653635cf4254b214c708062a56d794e116b1ee52d0931c8510c01bdab49ca307b9ac5a928398a418820 (24*h.val+g.val))
def inv (g : G) := Fin.ofNat 24 (CAP.slot 5 0xadaf46c9467ae67745256410418820 g.val)
def pairs : List Edge := [(0, 15),(0, 2),(0, 21),(0, 3),(0, 13),(0, 19),(0, 12),(0, 10),(15, 2),(15, 18),(15, 3),(15, 19),(15, 8),(15, 20),(15, 4),(15, 16),(3, 19)]
def triples : List Tri := [(0, 15, 2),(0, 15, 21),(0, 15, 18),(0, 15, 3),(0, 15, 13),(0, 15, 11),(0, 15, 19),(0, 15, 12),(0, 15, 8),(0, 15, 9),(0, 15, 1),(0, 15, 6),(0, 15, 20),(0, 15, 4),(0, 15, 17),(0, 15, 7),(0, 15, 10),(0, 15, 5),(0, 15, 16),(0, 15, 14),(0, 2, 3),(0, 2, 11),(0, 2, 19),(0, 2, 12),(0, 2, 8),(0, 2, 9),(0, 2, 1),(0, 2, 6),(0, 2, 4),(0, 2, 7),(0, 2, 10),(0, 2, 5),(0, 2, 16),(0, 2, 14),(0, 21, 3),(0, 21, 13),(0, 21, 12),(0, 3, 13),(0, 3, 11),(0, 3, 19),(0, 3, 12),(0, 3, 6),(0, 3, 10),(0, 3, 14),(0, 13, 11),(0, 13, 7),(0, 13, 16),(0, 19, 12),(0, 19, 8),(0, 19, 10),(0, 19, 16),(0, 12, 8),(0, 12, 10),(0, 10, 14),(15, 2, 18),(15, 2, 3),(15, 2, 19),(15, 2, 12),(15, 2, 8),(15, 2, 1),(15, 2, 6),(15, 2, 20),(15, 2, 4),(15, 2, 17),(15, 2, 10),(15, 2, 16),(15, 2, 14),(15, 18, 3),(15, 18, 19),(15, 18, 1),(15, 18, 20),(15, 3, 19),(15, 3, 8),(15, 3, 20),(15, 3, 4),(15, 3, 16),(15, 19, 6),(15, 19, 20),(15, 19, 4),(15, 19, 17),(15, 19, 16),(15, 19, 14),(15, 8, 17),(15, 8, 16),(15, 20, 14),(3, 19, 6)]
def roots : List L := [0,15,3]
def marked : Fin 4 → Edge := ![(0, 3),(15, 20),(0, 2),(15, 16)]

set_option maxHeartbeats 50000000
set_option maxRecDepth 18000

theorem laws : ∀ g : G,
    (∀ i, action (inv g) (action g i) = i ∧ action g (action (inv g) i) = i) ∧
    (∀ h, comp (comp h g) (inv g) = h ∧ comp (comp h (inv g)) g = h) :=
  by decide +kernel

theorem permutes : ∀ g : G, ∀ i j : L,
    edge refCode i j = edge refCode (action g i) (action g j) ∧
    orbit i j = orbit (action g i) (action g j) :=
  by decide +kernel

theorem compose : ∀ g h : G, ∀ i, action (comp g h) i = action g (action h i) :=
  by decide +kernel

def sample (g : G) : Equiv.Perm L where
  toFun := action g
  invFun := action (inv g)
  left_inv i := ((laws g).1 i).1
  right_inv i := ((laws g).1 i).2

def right (g : G) : Equiv.Perm G where
  toFun h := comp h g
  invFun h := comp h (inv g)
  left_inv h := ((laws g).2 h).1
  right_inv h := ((laws g).2 h).2

theorem iso (g : G) : Iso refCode refCode (sample g) := fun i j => (permutes g i j).1

end T22.WeakOrbit
