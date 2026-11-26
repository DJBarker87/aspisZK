import AspisRR331Selected

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round333
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4 OraclePortCompactDraft
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
open AspisRR.Round324 AspisRR.Round326 AspisRR.Round331
attribute [local instance] Classical.propDecidable

/-- The selected source prefix is a prover under the actual campaign oracle.
The sampler, call code, node-independent compiler and decision remain arbitrary. -/
theorem selected_prefix_prover {Seed : Type}
    (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (D : LiteralByteProtocol.Decoder) (decision : Decision)
    {n k : Nat} (C : CampNK n k) (H : Bytes → State)
    (pre post : List KBlk) (L V : List (Bytes × State)) (inp : Input) (ok : Bool)
    (split : blocksAt sample code nc pc D decision H C 0 Round168.Fixed.initial =
      pre ++ .sub L inp ok V :: post) :
    ∃ P : Prover, eval H (AspisR33.HitMass.original D decision P) =
      ((submissionObservation pre L V inp ok).1,(inp,ok)) := by
  have count := (blocksAt_run sample code nc pc D decision H C 0
    Round168.Fixed.initial [] [] 0 []).2.2.2
  rw [split,List.filter_append,fs_sub,List.length_append,List.length_cons] at count
  obtain ⟨inp',present⟩ := countedSegmentAt_present sample code nc pc D decision C 0
    Round168.Fixed.initial (pre.filter KBlk.isSub).length H (by omega)
  have boundary := blocksAt_boundary sample code nc pc D decision H C 0 Round168.Fixed.initial
    (pre.filter KBlk.isSub).length inp' present
  rw [split,Round311.blockBoundary_selected] at boundary
  have same := Option.some.inj boundary
  have inputEq : inp' = inp := (congrArg (fun r => r.2.1) same).symm
  subst inp'
  let P : Prover := bind (countedSegmentAt sample code nc pc D decision C 0
    Round168.Fixed.initial (pre.filter KBlk.isSub).length) (fun o => .done (o.getD inp))
  refine ⟨P,?_⟩
  simpa only [P,AspisR33.HitMass.original_eval,eval_bind,present,Option.getD,eval,
    List.append_nil,submissionObservation] using same.symm

/-- The unrestricted Decision interface includes a decision accepting every input. -/
theorem always_accepts (D : LiteralByteProtocol.Decoder) (H : Bytes → State) (P : Prover) :
    (eval H (AspisR33.HitMass.original D (fun _ _ _ => .done true) P)).2.2 = true := by
  rw [AspisR33.HitMass.original_eval]
  change (eval H (AspisR33.Decision.verifier D (AspisR33.Run.input P H).stored
    (fun _ _ => .done true) (AspisR33.Run.input P H).statement
      (AspisR33.Run.input P H).proof)).2 = true
  rw [AspisR33.Decision.verifier_eval]
  rfl

/-- Acceptance for an arbitrary Decision does not supply the canonical-prefix
parser receipt. This is a local interface counterexample, not a counterexample
to the selected residual event or to the KS decision. -/
theorem arbitrary_decision_parser_obstruction (D : LiteralByteProtocol.Decoder)
    (H : Bytes → State) (x : Public) (stored : Bytes) :
    ∃ inp : Input, inp.statement = x ∧ inp.stored = stored ∧
      (eval H (AspisR33.HitMass.original D (fun _ _ _ => .done true) (.done inp))).2.2 = true ∧
      ∀ p : Parsed, AspisOneTx.parseReachedS inp.stored
        (AspisR33.Run.reached40 D (.done inp) H) ≠ some p := by
  let inp : Input := ⟨x,(fun _ => .payload ⟨[],by simp⟩),stored⟩
  refine ⟨inp,rfl,rfl,always_accepts D H (.done inp),?_⟩
  intro p parsed
  obtain ⟨root,word,b,initial,_,_⟩ := AspisRR.Round327.parsed_prefix D
    (fun _ _ _ => .done true) (.done inp) H p parsed
  change LiteralTranscript.Message.payload ⟨[],by simp⟩ = .initial root word at initial
  cases initial

#print axioms selected_prefix_prover
#print axioms always_accepts
#print axioms arbitrary_decision_parser_obstruction
end AspisRR.Round333
end
