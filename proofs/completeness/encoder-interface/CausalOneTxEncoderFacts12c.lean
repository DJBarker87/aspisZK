import CausalOneTxEncoder12c

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR (Public)
attribute [local instance] Classical.propDecidable

/-- Header proof independent of canonicality and semantic-record decoding. -/
theorem summed_header_tail12c (tail : Bytes) (h : tail.length = 55799) :
    AspisOneTx.acceptsSummed
      ([65,83,80,73,83,0,0,2,2,0,0,0,0,0,0,0] ++ tail) = true := by
  apply (AspisOneTx.acceptsSummed_iff _).mpr
  simp [AspisOneTx.summedMagic,h]

theorem encodeSummed_header12c (x : Public) (p : Publication)
    (cert : Certificate13p) (slots : MergedSlots13p) :
    AspisOneTx.acceptsSummed (encodeSummed12c x p (.packed13p cert slots)) = true := by
  have hl := encodeSummed_length12c x p cert slots
  unfold encodeSummed12c at hl ⊢
  simp only [List.append_assoc] at hl ⊢
  apply summed_header_tail12c
  simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢
  omega

/-- A small generic framing width fact; no concrete tree is normalized. -/
theorem semanticFrame_length12c (p : Publication) (r : Nat) :
    (semanticFrame12c p r).length =
      5 + (if 14 ≤ r then (AspisR1.OraclePortCompactDraft.rowShape r).2/2
        else (AspisR1.OraclePortCompactDraft.rowShape r).2) := by
  simp [semanticFrame12c,semanticStored12c,AspisR1.OraclePortCompactDraft.le32] <;> omega

/-- The raw certificate is the public pack result's six pairs in order. -/
theorem certificate_bytes_length12c (c : Certificate13p) :
    (c.val.flatMap claimsPayload13p).length = 384 := by
  have one : ∀ v : Pair13p, (claimsPayload13p v).length = 64 := by
    intro v
    simp [claimsPayload13p,encodeE13p,PVSim.Prelude.le]
  have each (vs : List Pair13p) : (vs.flatMap claimsPayload13p).length = 64*vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih => simp [one,ih]; omega
  rw [each,c.property]

#print axioms encodeSummed_header12c
#print axioms semanticFrame_length12c
#print axioms certificate_bytes_length12c
end PVSim.Causal
end
