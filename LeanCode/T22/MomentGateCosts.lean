import T22.RankMarkedSegment
import T22.MomentCells

/-! Marked gate inputs. The scalar debit on an inserted edge has mode
3; a nonedge uses the number of lost paths. -/
noncomputable section
namespace T22.Labelled.Seal

structure Gates where
  q : ℕ
  word : ℕ
  fees : List ℕ
  index : List ℕ
  table : List (List ℕ)

namespace Gates
def cost (g : Gates) (i j : Label) (k : ℕ) : ℤ :=
  if k < 4 then Factory.signed 128 (g.fees.getD i.val 0) (4*j.val+k) else 0

def code (g : Gates) (i j : Label) (k : ℕ) :=
  if k < 4 then Factory.pick g.table (CAP.slot 16 (g.index.getD i.val 0) (4*j.val+k)) else 0

def mode (Y : Config) (q : ℕ) (i j : Label) : ℕ :=
  if j ∈ Price.actual Y q i then 3 else Price.lost q (Price.actual Y q) i j

end Gates
end T22.Labelled.Seal
