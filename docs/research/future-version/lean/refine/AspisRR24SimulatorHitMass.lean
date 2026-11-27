import AspisRR23ParsedSeparation

/-! The repaired S-site subevent, under the full interpreter law. This is
one arm of the mixed first-hit argument, not a bound on plain KSFail. The
visit list is analysis DATA; its operational assembly remains to be attached. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Repaired.SimulatorHitMass
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
variable {Tape : Type}
attribute [local instance] Classical.propDecidable

/-- Invocation/suffix DATA. Attaching after to all later operational reads
is an execution-assembly obligation, not a property of this carrier. -/
structure Visit (Tape : Type) where
  publicInput : Public
  history : History
  call : JointCall Tape
  weight : ℚ
  after : List (Bytes × State)

structure Observation (Tape : Type) where
  visits : List (Visit Tape)
  input : Input
  whole : List (LiteralTranscript.Message × LiteralTranscript.Challenge)

/-- Existential choice of call/site can depend on the final adaptive result.
No union over the calls is paid: every such hit implies the SAME Coll event. -/
def FreshSimulatorHit (drawn : DrawsObserver Tape)
    (r : View Bytes State (Observation Tape)) : Prop :=
  ∃ v ∈ r.2.visits,
    (∀ root ∈ ParsedAttachment.parsedRoots r.2.input.stored,
      root ∉ (drawn v.publicInput v.history v.call).roots) ∧
    ∃ s ∈ scan AspisRows40.FinalStarts.decFinal 0 v.history.table (v.call.log ++ v.after),
      s.index < v.call.log.length ∧
      siteHit AspisRows40.FinalStarts.decFinal
        (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
          r.2.input.statement r.2.whole) s

/-- Restricted S-site mass, using the REPAIRED path Props and the existing
chronological full-log assembly domain. The execution hypotheses are explicit:
this does not assume a mixed KS estimate or a coverage-count bound. -/
theorem fresh_simulator_hit_mass (iv : State) (Q : Nat)
    (S : Simulator Tape) (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
    (source : SourcePathsFixed S drawn path)
    (P : Program Bytes State (Observation Tape))
    (budget : ∀ H : Bytes → State, firstReads emptyTable (eval H P).1 ≤ Q)
    (support : ∀ H : Bytes → State, ∀ v ∈ (eval H P).2.visits,
      (v.call,v.weight) ∈ S v.publicInput v.history ∧ 0 < v.weight)
    (complete : ∀ H : Bytes → State, ∀ v ∈ (eval H P).2.visits,
      (v.history.log ++ v.call.log).Sublist (eval H P).1)
    (decoder : ∀ H : Bytes → State, ∀ v ∈ (eval H P).2.visits,
      DecoderPathsFixed H (eval H P).1 v.history v.call
        (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (eval H P).2.input (eval H P).2.whole
          v.history v.after)) :
    lazyMean P emptyTable (fun r => indicator (FreshSimulatorHit drawn r)) ≤
      BinCombinedMerkleCollision.kappa Q := by
  apply le_trans _ (BinCombinedMerkleCollision.mass iv Q P budget)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  apply indicator_mono
  rintro ⟨v,member,fresh,s,site,within,hit⟩
  exact ParsedAttachment.final_simulator_hit_collision iv Q S drawn path source
    v.publicInput v.history (v.call,v.weight) (support H v member).1
    (support H v member).2 H (eval H P) (FS.eval_consistent H P)
    (budget H) (complete H v member) v.after (eval H P).2.input (eval H P).2.whole
    (decoder H v member) fresh s site within hit

#check @fresh_simulator_hit_mass
#print axioms fresh_simulator_hit_mass
end AspisRR.Repaired.SimulatorHitMass
end
