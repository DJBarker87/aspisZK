import AspisRR82ReadClassificationAudit
import AspisRR77ChainedGuard

/-! Round 83 separation STOP at the unrestricted model byte boundary.
This is not a client execution or a source-to-model refinement. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round83
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50
attribute [local instance] Classical.propDecidable

def absorbedState : State := fun j => if j.val = 0 then 0x10 else 0

def overlappingSalt : State := fun j => if j.val = 26 then 160 else 0

/-- Only 39 literal bytes reduce here. The leaf payload has length five.
The source's production fixed-width leaves are not asserted to have this width. -/
theorem row_zero_is_salted_leaf :
    RawTranscriptFrameBytes.rowZero absorbedState =
      Fixed.saltedLeafAddress 0 [0,0,0,0,0] overlappingSalt := by
  rfl

/-- A genuine initial read and its received-state row-zero absorb. The empty
returned event list is explicit; no ordinary opening is used. -/
def prefixCode (root : State) :
    Unit → Public → History → Program Bytes State (JointCall SRun) :=
  fun _ x h => .ask (Fixed.semanticStartAddress x root) fun s =>
    .ask (RawTranscriptFrameBytes.rowZero s) fun _ =>
      .done (Round47.replay x h ⟨[],[],none⟩)

theorem prefix_h4 (root : State) :
    Round77.HonestCodeWellFormed4 (prefixCode root) := by
  constructor
  · refine ⟨⟨?_,?_⟩,?_⟩
    · intro seed x h H
      simpa [prefixCode,Round49.emptyCode,eval] using
        Round54.honest_satisfier.1 seed x h H
    · intro seed x h H
      simpa [prefixCode,Round49.emptyCode,eval] using
        Round54.honest_satisfier.2 seed x h H
    · intro seed x h H
      simpa [prefixCode,Round49.emptyCode,eval] using
        Round68.honest_satisfier.2 seed x h H
  · intro seed x h H i s v hit
    cases i with
    | zero =>
      have eq := congrArg Prod.fst (Option.some.inj hit)
      exact False.elim (Round76.start_ne_challenge x root s eq)
    | succ i =>
      cases i with
      | zero =>
        have eq := congrArg List.length (congrArg Prod.fst (Option.some.inj hit))
        simp [RawTranscriptFrameBytes.rowZero,Fixed.challengeInput,bytes_length] at eq
      | succ i => simp [prefixCode,eval] at hit

/-- The second read is FIRST at that exact salted-leaf byte address, has a
received-state ChainAt witness in the same log, and has no structured save.
No collision exclusion is assumed or concluded. -/
theorem first_transcript_leaf_without_tree (x : Public) (root : State) :
    let K : Bytes → State := fun _ => absorbedState
    let z := eval K (prefixCode root () x Provenance.empty.history)
    let a := Fixed.saltedLeafAddress 0 [0,0,0,0,0] overlappingSalt
    z.1[1]? = some (a,absorbedState) ∧
    (∀ q ∈ z.1.take 1, q.1 ≠ a) ∧
    Round77.ChainAt x z.1 root (fun _ => []) 1 1 absorbedState ∧
    (∀ t l, ¬ Round49.Saved z.2.privateRun t l) := by
  intro K z a
  have different : Fixed.semanticStartAddress x root ≠ a := by
    intro eq
    have head := congrArg List.head? eq
    simp [Fixed.semanticStartAddress,RawTranscriptFrameBytes.publicInit,
      RawTranscriptFrameBytes.semanticDomain,a,Fixed.saltedLeafAddress,
      BinMerkle32Leaf.leafInput] at head
  refine ⟨?_,?_,?_,?_⟩
  · simpa [z,prefixCode,eval,K,a] using congrArg
      (fun b => some (b,absorbedState)) row_zero_is_salted_leaf
  · intro q mem
    have eq : q = (Fixed.semanticStartAddress x root,absorbedState) := by
      simpa [z,prefixCode,eval,K] using mem
    subst q
    exact different
  · apply Round77.ChainAt.step 0 0 1 absorbedState absorbedState
      (Round77.ChainAt.start 0 absorbedState (by rfl)) (by omega) (by omega)
    rfl
  · intro t l
    simp [z,prefixCode,eval,Round47.replay,Round49.Saved]

#print axioms row_zero_is_salted_leaf
#print axioms prefix_h4
#print axioms first_transcript_leaf_without_tree
end AspisRR.Round83
end
