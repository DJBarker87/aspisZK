import AspisRR77ChallengeBinding
import RawCutLiteralStateSuccessor
import RawCutLiteralTranscriptSuccessor
import AspisRR73TranscriptQueries

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round77
open FS FS2 FS2.Duplex
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisR1

def actualState (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (r : Nat) : State :=
  UnifiedSampler.stateOf SelectedTranscriptParams.params
    (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf r))

theorem sampler_erased (i : Nat) (P : LiteralTranscript.Prefix)
    (m : LiteralTranscript.Message) (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase m = .payload b) :
    LiteralByteSampler.samp i P m = LiteralByteSampler.samp i P (.payload b) := by
  unfold LiteralByteSampler.samp LiteralTranscript.samp
  rw [shape]
  rfl

theorem actual_ordinary (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (r : Nat)
    (hr0 : r ≠ 0) (hr26 : r ≠ 26) (hr31 : r ≠ 31)
    (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf r) = .payload b) :
    actualState D H x pf (r+1) = H (Fixed.advanceInput
      (H (RawTranscriptFrameBytes.absorb (actualState D H x pf r) r b.val))) := by
  rw [actualState,RawCutLiteralTranscriptSuccessor.actual_successor_state]
  change (eval H (LiteralByteSampler.samp r _ (pf r)).toProgram).2.2 = _
  rw [sampler_erased r _ _ b shape,
    RawCutLiteralStateSuccessor.ordinary_payload_state H _ b r hr0 hr26 hr31]
  rw [OraclePortFrameShapesC6.absorb_bytes]
  rw [advanceA,Addr.toBytes_ofBytes]
  rfl

theorem actual_reseed (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (b : SelectedTranscriptParams.Message)
    (shape : LiteralTranscript.erase (pf 26) = .payload b) :
    actualState D H x pf 27 = H (RawTranscriptFrameBytes.reseed x.tag
      (H (Fixed.advanceInput
        (H (RawTranscriptFrameBytes.absorb (actualState D H x pf 26) 26 b.val))))) := by
  rw [actualState,RawCutLiteralTranscriptSuccessor.actual_successor_state]
  change (eval H (LiteralByteSampler.samp 26 _ (pf 26)).toProgram).2.2 = _
  rw [sampler_erased 26 _ _ b shape,
    RawCutLiteralStateSuccessor.reseed_payload_state H _ b]
  rw [OpeningReseedFrame.addr_bytes,OraclePortFrameShapesC6.absorb_bytes,
    advanceA,Addr.toBytes_ofBytes]
  have statement : (LiteralTranscript.erasePrefix
      ((LiteralByteProtocol.protocol D).transcript H x pf 26)).statement = x := by
    exact FS2.transcript_statement _ H x pf 26
  rw [statement]
  rfl

/-- The byte recurrence used by the predicate is the semantic recurrence,
including the tag reseed, not a statement-binding assumption. -/
theorem semantic_build_step (H : Bytes → State) (x : Public) (c1 : State)
    (p : Nat → Bytes) (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 26) :
    buildState H x c1 p (2*r+2) = H (Fixed.advanceInput
      (H (RawTranscriptFrameBytes.absorb (buildState H x c1 p (2*r)) r (p r)))) := by
  have odd : (2*r+1) % 2 = 1 := by omega
  have div : (2*r+1-1)/2 = r := by omega
  rw [show 2*r+2 = (2*r+1)+1 by omega,buildState,
    show 2*r+1 = (2*r)+1 by omega,buildState]
  simp [producingInput,show 2*r+1 ≠ 0 by omega,show 2*r+1 ≠ 1 by omega,
    show 2*r+1 ≠ 55 by omega,show 2*r+1 ≤ 54 by omega,odd,div,
    show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
    show 2*r+2 ≠ 55 by omega,show 2*r+2 ≤ 54 by omega,
    show (2*r+2)%2 ≠ 1 by omega]

theorem opening_build_step (H : Bytes → State) (x : Public) (c1 : State)
    (p : Nat → Bytes) (r : Nat) (lo : 27 ≤ r) (hi : r ≤ 30) :
    buildState H x c1 p (2*r+3) = H (Fixed.advanceInput
      (H (RawTranscriptFrameBytes.absorb (buildState H x c1 p (2*r+1)) r (p r)))) := by
  have even : (2*r+2) % 2 = 0 := by omega
  have div : (2*r+2-56)/2+27 = r := by omega
  rw [show 2*r+3 = (2*r+2)+1 by omega,buildState,
    show 2*r+2 = (2*r+1)+1 by omega,buildState]
  simp [producingInput,show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
    show 2*r+2 ≠ 55 by omega,show ¬ 2*r+2 ≤ 54 by omega,
    show 2*r+2 ≤ 64 by omega,even,div,
    show 2*r+3 ≠ 0 by omega,show 2*r+3 ≠ 1 by omega,
    show 2*r+3 ≠ 55 by omega,show ¬ 2*r+3 ≤ 54 by omega,
    show 2*r+3 ≤ 64 by omega,show (2*r+3)%2 ≠ 0 by omega]

#print axioms sampler_erased
#print axioms actual_ordinary
#print axioms actual_reseed
#print axioms semantic_build_step
#print axioms opening_build_step
end AspisRR.Round77
end
