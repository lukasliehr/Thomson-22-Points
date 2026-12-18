import T22.RefStrongBound
import T22.RefContraction
import T22.LocalStrongDomain
import T22.FullData

/-! Common arithmetic for the final ordinary all-contact witnesses.
Only five distinct product domains occur. A pair with extra common
neighbors may use the weaker third-common-neighbor bound. -/
noncomputable section
namespace T22.Labelled.Seal
open T22.Labelled.Kronecker Entry
open MvPolynomial Factory
open scoped RealInnerProductSpace

def pairLayout : CAP.Wsos.Params := ⟨3000,30,900,26101,29,0,0,0,0,0,0,0,0,0,0⟩
def triLayout : CAP.Wsos.Params := ⟨480,37,45,361,8,4,0,0,0,0,0,48,0,0,0⟩

theorem pairSound : Sound pairLayout :=
  have h : CAP.Wsos.LayoutInj 29 30 900 := fun a b c a' b' c' h h' he =>
    have h₀ : a = a' := by omega
    have h₁ : b = b' := by omega
    ⟨h₀,h₁, by omega⟩
  ⟨h, by decide, by decide, by decide, by decide⟩

theorem triSound : Sound triLayout :=
  ⟨CAP.Wsos.layoutInj_8, by decide, by decide, by decide, by decide⟩

open Reference (Segments)
def seg : ℕ → Segments
  | 0 => Reference.contactSeg
  | 1 => Reference.sparseSeg
  | 2 => ⟨⟨-439/800,87/200,by norm_num⟩,
      ⟨⟨1225572370460820618/2^60,2029109094391865594/2^60,by norm_num⟩,
        by norm_num,by norm_num,by norm_num⟩⟩
  | 3 => ⟨⟨-357/718,47/100,by norm_num⟩,
      ⟨⟨1187005339302233646/2^60,1995063612384776929/2^60,by norm_num⟩,
        by norm_num,by norm_num,by norm_num⟩⟩
  | _ => ⟨⟨-989/2072,47/100,by norm_num⟩,
      ⟨⟨1187005339302233646/2^60,1981762138318864393/2^60,by norm_num⟩,
        by norm_num,by norm_num,by norm_num⟩⟩

def tag (q : ℕ) (i j : Label) := min 4 (Packed.Bern.tag q i j)
def segment (q : ℕ) (i j : Label) := seg (tag q i j)

theorem tag_swap (q : ℕ) (i j : Label) : tag q i j = tag q j i :=
  by simp only [tag,Packed.Bern.tag,Rank.edge_swap q i j,Rank.common_swap q i j]

set_option maxHeartbeats 1000000 in
theorem limits {v : ℕ} (h : v < 9) : (seg (min 4 v)).prod.lo ≤ Packed.Bern.lo v ∧
    Packed.Bern.hi v ≤ (seg (min 4 v)).prod.hi :=
  by interval_cases v <;> norm_num [min_def,seg,Reference.contactSeg,Reference.sparseSeg,
      Packed.Bern.lo,Packed.Bern.hi,Packed.Bern.floor]

theorem inBox {q : ℕ} {Y : Config} (hs : Census.State Y q) (hp : Price.Compatible Y q)
    (hf : Census.Full Y q) (hn : Packed.Bern.Nonedges Y q) :
    InBox (fun i j => (segment q i j).prod) Y :=
  have h {i j : Label} (e : i < j) : ⟪Y i,Y j⟫ ∈ Set.Icc (segment q i j).prod.lo (segment q i j).prod.hi :=
    have b := Packed.Bern.tag_domain hs hf hn e
    have l := limits (Packed.Bern.tag_lt hp hf i j)
    ⟨l.1.trans b.1,b.2.trans l.2⟩
  fun i j e => (lt_or_gt_of_ne e).elim h (fun g => by
    simpa only [segment,tag_swap q i j,real_inner_comm (Y i) (Y j)] using h g)

end T22.Labelled.Seal
