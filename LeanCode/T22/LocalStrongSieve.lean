import T22.LocalStrongReplay

/-! The ordinary all-contact sieve, at depth five. Each hint is a
position relative to the first active Bernstein row. -/
namespace T22.Strong.Ordinary
open CAP Rank Rank.Labels Packed Packed.Fast
noncomputable section

def finish32 : Range := fun _ _ => 32

def ticket (tags hints : ℕ) (l u : Range)
    (g₀ g₁ g₂ g₃ g₄ g₅ g₆ : ℕ) (i j : ℕ) :=
  if Nat.blt i j then
    let v := Nat.add i (Nat.mul 23 j)
    let k := index i j
    contribution 32 (Bern.cols 32 (slot 4 tags k))
      (slot 40 g₀ v) (slot 40 g₁ v) (slot 40 g₂ v) (slot 40 g₃ v)
      (slot 40 g₄ v) (slot 40 g₅ v) (slot 40 g₆ v)
      (l (vertex i) (vertex j)) (u (vertex i) (vertex j)) (slot 9 hints k)
  else 0

def totalOK (m t : ℕ) : Bool :=
  Nat.blt m bad &&
    Nat.blt
      (Nat.add (Nat.mul 18528753615 72057594037927936)
        (Nat.mul 100000000 (Nat.add (Nat.mul 231 4611686035607257088)
          (Nat.mul 67108864 t))))
      (Nat.mul 100000000 (Nat.add m (Nat.mul 67108864 (7*22*34359738368))))

def checkGrams (tags hints : ℕ) (l u : Range)
    (g₀ g₁ g₂ g₃ g₄ g₅ g₆ : ℕ) : Bool :=
  totalOK
    (tot (fun i => tot (ticket tags hints l u g₀ g₁ g₂ g₃ g₄ g₅ g₆ i) 22) 22)
    (s7 (diag g₀) (diag g₁) (diag g₂) (diag g₃) (diag g₄) (diag g₅) (diag g₆))

def checkLeaf (tags n hints : ℕ) (l u : Range) : Bool :=
  let g := Packed.Fast.sieve.G n
  frcN (g 0) fun a => frcN (g 1) fun b => frcN (g 2) fun c =>
    frcN (g 3) fun d => frcN (g 4) fun e => frcN (g 5) fun f => frcN (g 6) fun g' =>
      checkGrams tags hints l u a b c d e f g'

inductive Node where
  | leaf (factors hints : ℕ)
  | cut (i j : Fin 22) (k : ℕ) (a b : Node)

def Node.check (tags : ℕ) : Node → Range → Range → Bool
  | .leaf n w, l, u => checkLeaf tags n w l u
  | .cut i j k a b, l, u =>
      a.check tags l (setCut u i j k) && b.check tags (setCut l i j k) u

def Witness (q : ℕ) := ∃ tags t, tagOk q tags = true ∧ Node.check tags t start finish32 = true

end
end T22.Strong.Ordinary
