import T22.PriceChartDetail
import Lean.Elab.Term
import CAPNumeral.Hex

/-! Source transport for the chart witness. The decoder proposes literals
only. The ordinary price, graph, norm, star and tensor tests still run on
the entire expanded ticket, with the graph supplied by the checked stream. -/
namespace T22.Price.Chart.Transport
open Lean Elab Term

def triple (a b c : ℕ) : Fin 3 → ℕ := ![a,b,c]
def five (a b c d e : ℕ) : Fin 5 → ℕ := ![a,b,c,d,e]

private def readBits (n w : ℕ) := n &&& ((1 <<< w) - 1)

private def adjacent (q i j : ℕ) : Bool :=
  i != j && q.testBit (233 - (min i j + max i j * (max i j - 1) / 2))

private def background (w : ℕ) :=
  (((1 <<< (484*w))-1) / ((1 <<< w)-1)) <<< (w-1)

private def copied (x w j v : ℕ) : ℕ :=
  x ^^^ ((v ^^^ (1 <<< (w-1))) <<< (w*j))

private def norm (x : ℕ) : ℕ := Id.run do
  let mut s := 0
  for j in [0:3] do
    let u := readBits (x >>> (j*34)) 34
    let v := (u - 2^33) + (2^33-u)
    s := s + v*v
  if s == 0 then return 0
  return Nat.sqrt (s-1)+1

private def expand (raw : ℕ) : Option (Array ℕ) := do
  let q := readBits raw 234
  let factors := readBits (raw >>> 234) 12672
  let t := readBits (raw >>> 12906) 28
  let lo := readBits (raw >>> 12934) 28
  let hi := readBits (raw >>> 12962) 28
  let stars := readBits (raw >>> 12990) 880
  let angle := readBits (raw >>> 13870) 748
  let mut bits := raw >>> 14618
  let mut addr := 0
  let mut nb : Array ℕ := #[]
  for i in [0:22] do
    let mut m := 0
    let mut c := 0
    let mut lane := 0
    for j in [0:22] do
      if adjacent q i j then
        m := m + (1 <<< j)
        lane := lane + (j <<< (5*c))
        c := c + 1
    guard (c ≤ 10)
    nb := nb.push m
    addr := addr + ((lane + (c <<< 50)) <<< (64*i))
  let mut arcs := background 28
  let mut losses := background 28
  let mut pairs := background 64
  let mut coords := Array.replicate 11 (background 34)
  let mut first := 0
  let mut last := 0
  let mut totalP := 0
  let mut totalM := 0
  let mut perP := 0
  let mut perM := 0
  let mut beta := 0
  let mut shift := background 64
  let mut edges := 0
  for i in [0:22] do
    for j in [i+1:22] do
      let k := 22*i+j
      let l := 22*j+i
      let loss := readBits bits 28
      losses := copied (copied losses 28 k loss) 28 l loss
      pairs := copied pairs 64 k (readBits (bits >>> 28) 64)
      bits := bits >>> 92
      if adjacent q i j then
        edges := edges + 1
        let cm := nb[i]! &&& nb[j]!
        let mut u := 22
        let mut v := 22
        for h in [0:22] do
          if cm.testBit h then
            if u == 22 then u := h else v := h
        guard (u < v && v < 22)
        first := first + (u <<< (5*k))
        last := last + (v <<< (5*k))
        arcs := copied (copied arcs 28 k (readBits bits 28)) 28 l (readBits (bits >>> 28) 28)
        bits := bits >>> 56
        let a := norm bits
        let b := norm (bits >>> 102)
        perP := perP + (a <<< (33*k))
        perM := perM + (b <<< (33*k))
        totalP := totalP + (a <<< (48*(22*u+v)))
        totalM := totalM + (b <<< (48*(22*u+v)))
        for h in [0:11] do
          let val := readBits bits 34
          coords := coords.modify h (fun z => copied z 34 k val)
          bits := bits >>> 34
        beta := beta + (readBits bits 32 <<< (32*k))
        shift := copied shift 64 k (readBits (bits >>> 32) 64)
        bits := bits >>> 96
  guard (edges == 60 && bits == 0)
  return #[factors,arcs,losses,t,lo,hi,pairs,stars,first,last] ++ coords.extract 0 6 ++
    #[totalP,totalM,perP,perM,angle,beta] ++ coords.extract 6 11 ++ #[shift,addr]

elab "chartTicket% " data:str : term => do
  let bs := data.getString.toUTF8
  if bs.size != 16858 then throwError "unexpected packed chart size"
  let some x := CAP.Transport.hexValue bs 0 bs.size | throwError "invalid hexadecimal chart"
  let some numbers := expand x | throwError "invalid chart shape"
  let words := numbers.map mkRawNatLit
  let p := mkAppN (mkConst ``T22.Price.Replay.Payload.mk) (words.extract 0 8)
  let a := mkAppN (mkConst ``triple) (words.extract 10 13)
  let b := mkAppN (mkConst ``triple) (words.extract 13 16)
  let n := mkAppN (mkConst ``T22.Price.Chart.Nonedge.Input.mk)
    (#[p,words[8]!,words[9]!,a,b] ++ words.extract 16 20)
  let shares := mkAppN (mkConst ``five) (words.extract 22 27)
  let d := mkAppN (mkConst ``T22.Price.Chart.Detail.mk) #[n,words[20]!,words[21]!,shares,words[27]!]
  return mkAppN (mkConst ``Prod.mk [Level.zero,Level.zero])
    #[mkConst ``T22.Price.Chart.Detail,mkConst ``Nat,d,words[28]!]

end T22.Price.Chart.Transport
