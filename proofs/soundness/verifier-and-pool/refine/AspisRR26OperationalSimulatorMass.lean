import AspisRR26VisitSupport
import AspisRR24SimulatorHitMass

/-! Operational restricted simulator-visit mass. Support and full-log assembly
are derived, rather than supplied as new hypotheses. This is not plain KSFail. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O R : Type}
attribute [local instance] Classical.propDecidable

structure Snapshot (Tape O : Type) where
  log : List (Bytes × State)
  output : O
  origins : List Origin
  visits : List (Invocation Tape)

def snapshot (H : Bytes → State) (P : Trace Tape O) : Snapshot Tape O :=
  ⟨(run H P).1,(run H P).2.1,(run H P).2.2.1,(run H P).2.2.2⟩

/-- Execute each ordinary query once and return analysis data only at the end. -/
def observe : Trace Tape O → Program Bytes State (Snapshot Tape O)
  | .done o => .done ⟨[],o,[],[]⟩
  | .ask origin a next => .ask a fun v =>
      bind (observe (next v)) fun s =>
        .done ⟨(a,v)::s.log,s.output,origin::s.origins,s.visits⟩
  | .visit x h call next => bind (observe next) fun s =>
      .done ⟨s.log,s.output,s.origins,⟨x,h,call,s.log⟩::s.visits⟩

theorem eval_observe (H : Bytes → State) (P : Trace Tape O) :
    eval H (observe P) = ((snapshot H P).log,snapshot H P) := by
  induction P with
  | done o => rfl
  | ask origin a next ih =>
      simp only [observe, eval, eval_bind, ih, AspisV8R19.OracleProgramOps.bind,
        snapshot, run, List.append_nil]
  | visit x h r next ih =>
      simp only [observe, eval_bind, ih, eval, snapshot, run, List.append_nil]

/-- Any public adaptive continuation receives the SAME outcome after the
SAME query program. The private visits are analysis-only. -/
theorem observe_erase (P : Trace Tape O) (k : O → Program Bytes State R) :
    bind (observe P) (fun s => k s.output) = bind (erase P) k := by
  induction P with
  | done o => rfl
  | ask origin a next ih =>
      simp only [observe, erase, AspisV8R19.OracleProgramOps.bind]
      congr 1; funext v
      rw [AspisR33.program_bind_assoc]
      exact ih v
  | visit x h r next ih =>
      rw [observe, AspisR33.program_bind_assoc]
      exact ih

/-- Final roots and final classifier are part of the event, never a causal
mark or an unconditional simulator premise. -/
def FreshVisitHit (drawn : DrawsObserver Tape)
    (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (s : Snapshot Tape (Outcome × Bool)) : Prop :=
  ∃ v ∈ s.visits,
    (∀ root ∈ ParsedAttachment.parsedRoots s.output.1.forgery.stored,
      root ∉ (drawn v.publicInput v.history v.call).roots) ∧
    ∃ site ∈ scan AspisRows40.FinalStarts.decFinal 0 v.history.table (v.call.log ++ v.after),
      site.index < v.call.log.length ∧
      siteHit AspisRows40.FinalStarts.decFinal
        (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
          s.output.1.forgery.statement (whole s.output)) site

/-- One full-log collision charge, independent of the number of visits.
The existing SourcePathsFixed and per-visit DecoderPathsFixed guards are
retained. Neither a mixed KS estimate nor visit support/completeness is assumed. -/
theorem operational_fresh_visit_mass (iv : State) (Q n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (S : AspisRR.Repaired.Simulator Tape)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (law : ConditionalTableLawFixed S n code)
    (drawn : DrawsObserver Tape) (path : PathsObserver Tape)
    (source : SourcePathsFixed S drawn path)
    (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    (∀ H : Bytes → State, firstReads emptyTable (eval H (erase P)).1 ≤ Q) →
    (∀ H : Bytes → State, ∀ v ∈ (run H P).2.2.2,
      DecoderPathsFixed H (run H P).1 v.history v.call
        (path v.publicInput v.history v.call)
        (ParsedAttachment.finalObserver (run H P).2.1.1.forgery
          (whole (run H P).2.1) v.history v.after)) →
    lazyMean (observe P) emptyTable (fun r => indicator (FreshVisitHit drawn whole r.2)) ≤
      BinCombinedMerkleCollision.kappa Q := by
  intro P budget decoder
  have trace_eq (H : Bytes → State) : (eval H (observe P)).1 = (run H P).1 := by
    rw [eval_observe]; rfl
  have counted (H : Bytes → State) : firstReads emptyTable (eval H (observe P)).1 ≤ Q := by
    rw [trace_eq]
    have eq := congrArg Prod.fst (run_projection H P)
    rw [eq]
    exact budget H
  apply le_trans _ (BinCombinedMerkleCollision.mass iv Q (observe P) counted)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  apply indicator_mono
  intro hit
  rw [eval_observe] at hit
  obtain ⟨v,member,fresh,site,selected,within,bad⟩ := hit
  obtain ⟨weight,support,positive⟩ :=
    operational_visit_support H n sample S code law nc pc adv D d v member
  have complete := (operational_visit_complete H n c sample code provider nc pc adv D d v member).2
  have dec := decoder H v member
  rw [← trace_eq H] at complete dec
  have input_eq : (snapshot H P).output = (run H P).2.1 := rfl
  have collision := ParsedAttachment.final_simulator_hit_collision iv Q S drawn path source
    v.publicInput v.history (v.call,weight) support positive H (eval H (observe P))
    (FS.eval_consistent H (observe P)) (counted H) complete v.after
    (run H P).2.1.1.forgery (whole (run H P).2.1) dec fresh site selected within bad
  exact collision

#check @eval_observe
#print axioms eval_observe
#check @observe_erase
#print axioms observe_erase
#check @operational_fresh_visit_mass
#print axioms operational_fresh_visit_mass
end AspisRR.VisitTrace
end
