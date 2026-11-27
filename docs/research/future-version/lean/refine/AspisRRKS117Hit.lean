import AspisRRKSW4Statement
import AspisRRKS105Frame

/-! Conditional single-pass assembly on the actual nodeC log. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKS117
open AspisRR.RoundKSW4
open FS FS2 FS2.Duplex R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.OracleResampling
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 AspisR1.OraclePortStoredExperimentC4 AspisR1.OraclePortStoredAdmissionC4
open AspisR1.OraclePortCompactDraft
open AspisOneTx AspisR33 AspisR33.Run AspisRR.RoundKS14
open AspisCharge40
attribute [local instance] Classical.propDecidable

def Decodes40Dec (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView) : Prop :=
  ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
    ∃ own pend g, dec a (tableBefore emptyTable v.1 a) = some (own,pend,g) ∧
      bfollow g (traceFrom v.1 a) own pend (tableBefore emptyTable v.1 a) =
        some (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 n,
          effectiveMessage D s H v.2.1.1 v.2.1.2 n,
          (eval H (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n).toProgram).2)

/-- Nonempty sampler chains suffice for every classified decoder, including NodeDecOf.
There is no additional condition on the BDec parameter. -/
theorem chains_read (D : LiteralByteProtocol.Decoder) :
    ChainsRead (AspisRows40.Protocol.protocol D) := AspisRec40.CleanRun.chains_read D

attribute [local irreducible] R0C.V3.hitsChain3 GenericNoHit.hitFrom AspisAcceptance.bad
  AspisRows40.Protocol.protocol transcriptR33 effectiveProof LiteralByteProtocol.protocol

/-- Generic adapter on data: no oracle-dependent prover is constructed. -/
theorem hit_implies_chain (dec : AspisRows40.Starts.BDec) (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (v : RawCutProverCompiler.RunView)
    (reads : ∀ n a, n < 40 → firstCell (chainR33 (pr D) s H v.2.1.1 v.2.1.2 n) = some a →
      a ∈ v.1.map Prod.fst)
    (hd : Decodes40Dec dec D s H v)
    (hit : GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS) v.2.1.1 []
      (transcriptR33 (pr D) s H v.2.1.1 v.2.1.2 40).rounds) :
    hitsChain3 dec (AspisCharge40.classifier40 AspisOneTx.decodePairS)
      emptyTable v.1 := by
  let e : RawCutProverCompiler.RunView := (v.1, ((v.2.1.1, effectiveProof D s H v.2.1.1 v.2.1.2), true))
  rw [transcript_effective] at hit
  rw [AspisRec40.CleanRun.classifier40_eq]
  refine StartChargeHit.hit_implies_chain (AspisRows40.Protocol.protocol D)
    (AspisAcceptance.bad AspisOneTx.decodePairS) dec H e
    ?_ (chains_read D) ?_ ?_
  · intro n a hn hf
    exact reads n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn) (by rw [chain_effective]; exact hf)
  · intro n a hn hf
    have h := hd n a (by simpa only [AspisRows40.Protocol.protocol_r] using hn) (by rw [chain_effective]; exact hf)
    rw [transcript_effective, effectiveMessage_eq, chain_effective] at h
    simpa only [e, AspisRows40.Protocol.protocol_msg, LiteralByteProtocol.protocol, FS2.Protocol.chal] using h
  · simpa only [AspisRows40.Protocol.protocol_r] using hit

#print axioms chains_read
#print axioms hit_implies_chain
end AspisRR.RoundKS117
end
