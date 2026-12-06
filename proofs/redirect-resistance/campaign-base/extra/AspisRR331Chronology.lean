import AspisRR330Boundary

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round331
open FS FS2 FS2.Duplex AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round318 AspisRR.Round320 AspisRR.Round322
open AspisRR.Round77
attribute [local instance] Classical.propDecidable

/-- Initial interleaved execution, with an arbitrary honest sampler and code. -/
abbrev campaign {s n k : Nat}
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) : Trace SRun OutcomeK :=
  gameNKAt sample code nc pc D decision C 0 [] [] 0 Round168.Fixed.initial []

/-- Provider-style chronology, with no property of the sampler required. -/
theorem campaign_visit_decomposition {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2) :
    (run H (campaign sample code nc pc D decision C)).1 =
      v.history.log ++ v.call.log ++ v.after := by
  exact invocation_decomposition H _ []
    (gameNK_aligned H s c sample code provider nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial [] (by intro a w hit; cases hit)) v member

/-- Every actual call inherits the named code-level chain property. -/
theorem campaign_visit_chained {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2) :
    LogTranscriptChained v.publicInput v.call.log := by
  have agree := AspisRR.Round224.vagree_member H _
    (Round321.gameNK_vagree H sample code nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial [] (by intro a w hit; cases hit)) v member
  obtain ⟨seed,actual⟩ := Round321.codeVisits_member H code _
    (Round321.gameNK_codeVisits H sample code nc pc D decision C 0 [] [] 0
      Round168.Fixed.initial []) v member
  have logged := (provider.2 seed v.publicInput v.history H).1
  have chain := chained seed v.publicInput v.history H
  rw [complete_agrees H v.history.table agree] at logged chain
  rw [actual,logged]
  exact chain

/-- Case (b)'s same-address argument on the actual full execution. The left
chain is a local receipt for the selected Q22 state, not a sampler premise.
The only exceptional event is the existing full-log collision event. -/
theorem campaign_inside_challenge_binding {s n k : Nat} (c : Nat)
    (sample : Nat → Fin s → Program Bytes State Public)
    (code : Fin s → Public → History → Program Bytes State (JointCall SRun))
    (provider : ChronologicalProviderFixed s c code)
    (chained : TranscriptChained code)
    (nc pc : Nat → Fin s) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (C : CampNK n k) (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable
      (eval H (erase (campaign sample code nc pc D decision C))).1 ≤ Q)
    (v : Invocation SRun)
    (member : v ∈ (run H (campaign sample code nc pc D decision C)).2.2.2)
    (x : Public) (root : State) (payload : Nat → Bytes)
    (d : Fin 8) (j idx : Nat) (state answer : State)
    (selectedChain : ChainAt x (run H (campaign sample code nc pc D decision C)).1
      root payload (64+d.val) j state)
    (inside : v.call.log[idx]? = some (Fixed.challengeInput state,answer)) :
    x = v.publicInput ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (campaign sample code nc pc D decision C))) := by
  let T := campaign sample code nc pc D decision C
  obtain ⟨otherRoot,otherPayload,phase,phaseIndex,valid,_,otherChain⟩ :=
    campaign_visit_chained c sample code provider chained nc pc D decision C H v member
      idx state answer inside
  have decomposition := campaign_visit_decomposition c sample code provider nc pc D decision C H v member
  have included : ∀ av ∈ v.call.log, av ∈ (run H T).1 := by
    intro av mem
    rw [decomposition]
    exact List.mem_append_left _ (List.mem_append_right _ mem)
  have projection := congrArg Prod.fst (run_projection H T)
  apply query_binding iv Q H (eval H (erase T)) (FS.eval_consistent H _) budget
    x v.publicInput (run H T).1 v.call.log
    (by intro av mem; rwa [← projection])
    (by intro av mem; rw [← projection]; exact included av mem)
    root otherRoot payload otherPayload d.val j phaseIndex phase state state
    (by omega) selectedChain otherChain valid rfl

/-- Fixture corollary only: the code clauses hold for every input and history.
No fixed-public fact about the sampler is used by this proof. -/
theorem genNK_inside_challenge_binding (node : NodeAddress)
    (width : ∀ l r, (node l r).length = 66)
    (head : ∀ l r, Round84.octet (node l r) 0 = 18)
    {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (decision : Decision)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (erase (genNK node tape C D decision))).1 ≤ Q)
    (v : Invocation SRun) (member : v ∈ (run H (genNK node tape C D decision)).2.2.2)
    (x : Public) (root : State) (payload : Nat → Bytes)
    (d : Fin 8) (j idx : Nat) (state answer : State)
    (selectedChain : ChainAt x (run H (genNK node tape C D decision)).1
      root payload (64+d.val) j state)
    (inside : v.call.log[idx]? = some (Fixed.challengeInput state,answer)) :
    x = v.publicInput ∨ BinCombinedMerkleCollision.Coll iv Q
      (eval H (erase (genNK node tape C D decision))) :=
  campaign_inside_challenge_binding (Round89.cellCount 18+75)
    (Round196.sampleN tape) (callCodeN node tape) (callN_provider node tape)
    (callN_classified node width head tape).1.2 Round155.tape Round155.tape D decision
    C H iv Q budget v member x root payload d j idx state answer selectedChain inside

#print axioms campaign_visit_decomposition
#print axioms campaign_visit_chained
#print axioms campaign_inside_challenge_binding
#print axioms genNK_inside_challenge_binding
end AspisRR.Round331
end
