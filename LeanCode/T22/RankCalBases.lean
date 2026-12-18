import T22.RankCalBasis0
import T22.RankCalBasis1
import T22.RankCalBasis2
import T22.RankCalBasis3
import T22.RankCalBasis4
import T22.RankCalBasis5
import T22.RankCalBasis6

namespace T22.Price.Cal
theorem accurate {d : ℕ} (h : d < 49) : Accurate d :=
  have ha : Rank.Scalar.span Accurate 0 49 :=
    ⟨accurate0,
      accurate1,
      accurate2,
      accurate3,
      accurate4,
      accurate5,
      accurate6,
      accurate7,
      accurate8,
      accurate9,
      accurate10,
      accurate11,
      accurate12,
      accurate13,
      accurate14,
      accurate15,
      accurate16,
      accurate17,
      accurate18,
      accurate19,
      accurate20,
      accurate21,
      accurate22,
      accurate23,
      accurate24,
      accurate25,
      accurate26,
      accurate27,
      accurate28,
      accurate29,
      accurate30,
      accurate31,
      accurate32,
      accurate33,
      accurate34,
      accurate35,
      accurate36,
      accurate37,
      accurate38,
      accurate39,
      accurate40,
      accurate41,
      accurate42,
      accurate43,
      accurate44,
      accurate45,
      accurate46,
      accurate47,
      accurate48,trivial⟩
  Rank.Scalar.span.get ha (Nat.zero_le _) h
#print axioms accurate
end T22.Price.Cal
