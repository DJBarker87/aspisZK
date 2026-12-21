import Priv3.Priv.P16.Binding
import Cost3.ByteExtractor

noncomputable section
namespace V2Model.Faerie
open V2.Sound.RO.Exchange V2.Sound.RO.Exchange.Strict.Sequential
open V2.ZK3.Campaign.Seeded.Online.Wire V2.Cost3
open scoped Classical

theorem wire :
    header = "UNPROVED:R1:PRIVATE-SALTED:SEMANTIC:FEE:V2v2-f5h-a2t-gaff-b21-q21-fg".toUTF8.data.toList ++
      [0,245,7,0,0] ∧
    header.length + 2037 + 32 = 2142 ∧
    headerBytes = "ASPIS5FG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ∧
    magicPrefix = headerBytes ∧
    replayByteTranscriptCost.total = 906120 ∧
    perAcceptanceCostByte.total = 99014419355 := by
  exact ⟨rfl, by rw [V2.SimSound3.header_length], rfl, by decide,
    replayByteTranscriptCost_exact.2.2, perAcceptanceCostByte_exact.2.2⟩

theorem rejectOld {Q : ℕ} (t : V2.Sound.RO.Exchange.Trace) (b : V2.Sound.RO.Exchange.Strict.Script Q)
    (x claims pub : Bytes) (stops : Stops)
    (old : x.take 16 = "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) :
    parseProof t b x claims stops pub = none := by
  have no : ¬ (pub.length = 2037 ∧ format x) := by
    intro ok
    exact (by decide : "ASPIS5BG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0 ≠
      "ASPIS5FG".toUTF8.data.toList ++ [2] ++ List.replicate 7 0) (old.symm.trans ok.2.2.1)
  simp only [parseProof, guard, no, ↓reduceIte]
  rfl

#print axioms wire
#print axioms rejectOld
#print axioms V2.SimSound3.absorb_ne_initial
#print axioms V2.Cost3.replayByteTranscriptM_cost_le
end V2Model.Faerie
