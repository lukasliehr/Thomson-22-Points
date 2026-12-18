import T22.RankTicketSound
import T22.RankTicketWords
import T22.RankSecondEnvelope

/-! Soundness for each selected 292 bank, with the original graph labels. -/
noncomputable section
namespace T22.Rank.Direct.Second
open CAP Census Labels
open scoped RealInnerProductSpace

variable {Y : Config} {r : Ticket} {m : Mode} {i j : Label}

theorem pair_le (hy : State Y r.graph) (hv : valid r.factor = true) (hij : i < j)
    (hd : fits m r.graph Y i j) :
    paid m r i j ≤ scaled 292 r.graph Y i j - (G Y i j)^2 + 2*(Z r.factor i j * G Y i j) :=
  have hz : Z r.factor i j = ((value r.factor i j : ℝ) - Bin.biasZ) / 2^24 := by
    rw [z_digit, ← slopes_eq hv, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,unit]
    ring
  have ht := envelope m (kind r.graph i j) (kind_valid hy.toValidCounts hij) hd.1 _ hd.2
    _ (value_lt hv i j) _ (slot_lt 10 r.hint (addr i j))
  by simpa only [Curve.support, paid, price, Curve.get, kind_key,hz,gram_apply,amount_pair,scaled,
    Nat.cast_ofNat] using! ht

theorem impossible (hy : State Y r.graph) (hc : check m r 0 = true)
    (hd : ∀ i j, i < j → fits m r.graph Y i j) : False :=
  eliminate hc hy (cost := paid m r)
    (fun _ _ hij => pair_le hy (decode _ hc).1 hij (hd _ _ hij)) (by simp)

theorem excluded_joint {g raw : ℕ} (hy : State Y g) (hc : pass .joint g raw = true) : False :=
  impossible (r := ticket g raw) (m := .joint) hy hc (fun _ _ => joint hy)

theorem excluded_full {g raw : ℕ} (hy : State Y g) (hf : Full Y g)
    (nc : Drawing.NoCross Y 0.470) (hc : pass .full g raw = true) : False :=
  impossible (r := ticket g raw) (m := .full) hy hc (fun _ _ => full hy hf nc)

end T22.Rank.Direct.Second
