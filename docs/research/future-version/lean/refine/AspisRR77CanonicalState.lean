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
  simp only [UnifiedSampler.absorb,absorbA,advanceA,Addr.toBytes_ofBytes]
  rfl

theorem actual_statement (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (r : Nat) :
    (LiteralTranscript.erasePrefix ((LiteralByteProtocol.protocol D).transcript H x pf r)).statement = x := by
  change ((LiteralByteProtocol.protocol D).transcript H x pf r).statement = x
  exact AspisRows40.Literal.transcript_statement _ H x pf r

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
  have statement : (LiteralTranscript.erasePrefix
      ((LiteralByteProtocol.protocol D).transcript H x pf 26)).statement = x := by
    exact actual_statement D H x pf 26
  rw [statement]
  simp only [OpeningReseedFrame.addr,UnifiedSampler.absorb,absorbA,advanceA,Addr.toBytes_ofBytes]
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
  simp [producingInput,show r ≠ 0 by omega,show 2*r+1 ≠ 0 by omega,show 2*r+1 ≠ 1 by omega,
    show 2*r+1 ≠ 55 by omega,show 2*r+1 ≤ 54 by omega,odd,div,
    show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
    show 2*r+2 ≠ 55 by omega,show 2*r+2 ≤ 54 by omega,
    show (2*r+2)%2 ≠ 1 by omega]

theorem opening_build_step (H : Bytes → State) (x : Public) (c1 : State)
    (p : Nat → Bytes) (r : Nat) (lo : 27 ≤ r) (hi : r ≤ 30) :
    buildState H x c1 p (2*r+3) = H (Fixed.advanceInput
      (H (RawTranscriptFrameBytes.absorb (buildState H x c1 p (2*r+1)) r (p r)))) := by
  have even : (2*r+2) % 2 = 0 := by omega
  have div : (2*r-54)/2+27 = r := by omega
  rw [show 2*r+3 = (2*r+2)+1 by omega,buildState,
    show 2*r+2 = (2*r+1)+1 by omega,buildState]
  simp [producingInput,show 2*r+2 ≠ 0 by omega,show 2*r+2 ≠ 1 by omega,
    show 2*r+2 ≠ 55 by omega,show ¬ 2*r+2 ≤ 54 by omega,
    show 2*r+2 ≤ 64 by omega,even,div,
    show 2*r+3 ≠ 0 by omega,show 2*r+3 ≠ 1 by omega,
    show 2*r+3 ≠ 55 by omega,show ¬ 2*r+3 ≤ 54 by omega,
    show 2*r+3 ≤ 64 by omega,show (2*r+3)%2 ≠ 0 by omega]

def beforePhase (r : Nat) : Nat := if r ≤ 26 then 2*r else 2*r+1

theorem actual_initial (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
    (shape : pf 0 = .initial c1 word) (p : Nat → Bytes) :
    actualState D H x pf 1 = buildState H x c1 p 2 := by
  rw [actualState,RawCutLiteralTranscriptSuccessor.actual_successor_state]
  change (eval H (LiteralByteSampler.samp 0 _ (pf 0)).toProgram).2.2 = _
  rw [shape,RawCutLiteralStateSuccessor.initial_state]
  simp only [PublicInitFrame.addr_bytes,PublicInitFrame.row0_bytes,
    advanceA,Addr.toBytes_ofBytes]
  rfl

theorem actual_before (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (x : Public) (pf : LiteralProtocol.Proof) (c1 : State) (word : LiteralTranscript.C1Word)
    (b : Nat → SelectedTranscriptParams.Message)
    (initial : pf 0 = .initial c1 word)
    (payload : ∀ r, 0 < r → r ≤ 31 → LiteralTranscript.erase (pf r) = .payload (b r))
    (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 31) :
    actualState D H x pf r = buildState H x c1 (fun r => (b r).val) (beforePhase r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases zero : r = 0
    · subst r
      exact actual_initial D H x pf c1 word initial _
    have previous := ih (by omega) (by omega)
    by_cases reseed : r = 26
    · subst r
      rw [actual_reseed D H x pf (b 26) (payload 26 (by omega) (by omega)),previous]
      change _ = buildState H x c1 (fun r => (b r).val) 55
      rw [buildState]
      change _ = H (RawTranscriptFrameBytes.reseed x.tag (buildState H x c1 (fun r => (b r).val) 54))
      rw [semantic_build_step H x c1 _ 26 (by omega) (by omega)]
      rfl
    · rw [actual_ordinary D H x pf r zero reseed (by omega) (b r)
        (payload r (by omega) (by omega)),previous]
      by_cases semantic : r ≤ 25
      · have step := semantic_build_step H x c1 (fun r => (b r).val) r (by omega) (by omega)
        simpa [beforePhase,show r ≤ 26 by omega,show r+1 ≤ 26 by omega,
          Nat.mul_add,Nat.add_assoc] using step.symm
      · have step := opening_build_step H x c1 (fun r => (b r).val) r (by omega) (by omega)
        simpa [beforePhase,show ¬ r ≤ 26 by omega,show ¬ r+1 ≤ 26 by omega,
          Nat.mul_add,Nat.add_assoc] using step.symm

#print axioms sampler_erased
#print axioms actual_ordinary
#print axioms actual_statement
#print axioms actual_reseed
#print axioms semantic_build_step
#print axioms opening_build_step
#print axioms actual_initial
#print axioms actual_before
end AspisRR.Round77
end
