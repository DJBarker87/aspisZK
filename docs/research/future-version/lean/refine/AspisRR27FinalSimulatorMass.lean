import AspisRR27SimulatorLocalization

/-! Actual final-attached simulator-origin event, bounded by one collision
charge. The final transcript never determines a predictable paid mark. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.VisitTrace
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.CausalFirstHitUnionBound
open AspisRR.Repaired AspisRR.KSSelectedScan AspisRR.FinalTranscriptClassifier
open AspisR1 OraclePortStoredExperimentC4
variable {Tape O X M C Y : Type}
attribute [local instance] Classical.propDecidable

/-- Recover the origin-gated KS predicate from the observed chronological
origins and log. No private tape or final-proof field chooses an origin. -/
def LoggedHit (origin : Origin) (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop) :
    List Origin → Table Bytes State → List (Bytes × State) → Prop
  | [], _, _ => False
  | _::_, _, [] => False
  | actual::origins, t, (a,v)::rest =>
      (actual = origin ∧ AspisRR.MarkedMass.Start dec bad t a ((a,v)::rest)) ∨
        LoggedHit origin dec bad origins (put t a v) rest

theorem loggedHit_eq (origin : Origin) (dec : Dec X M C Bytes State Y)
    (bad : Prefix X M C → M → Table Bytes State → C → Prop)
    (H : Bytes → State) (P : Trace Tape O) (t : Table Bytes State) :
    LoggedHit origin dec bad (run H P).2.2.1 t (run H P).1 ↔
      OriginHit origin dec bad H P t [] := by
  induction P generalizing t with
  | done o => rfl
  | ask actual a next ih =>
      simp only [LoggedHit, run, OriginHit, mark, erase, eval, List.append_nil,
        AspisRR.MarkedMass.Hit, choose, decide_eq_true_eq]
      have step := ih (H a) (put t a (H a))
      simp only [OriginHit, List.append_nil] at step
      rw [step, ← congrArg Prod.fst (run_projection H (next (H a)))]
  | visit x h r next ih => exact ih t

/-- Freshness is relative to every ACTUALLY recorded invocation. This is the
all-fresh root branch, not a restriction on plain KSFailure. -/
def FreshSimulatorStart (drawn : DrawsObserver Tape)
    (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge))
    (s : Snapshot Tape (Outcome × Bool)) : Prop :=
  (∀ v ∈ s.visits, ∀ root ∈ ParsedAttachment.parsedRoots s.output.1.forgery.stored,
    root ∉ (drawn v.publicInput v.history v.call).roots) ∧
  LoggedHit .simulator AspisRows40.FinalStarts.decFinal
    (attached (AspisAcceptance.bad AspisOneTx.decodePairS)
      s.output.1.forgery.statement (whole s.output)) s.origins emptyTable s.log

/-- The former simulator-start-to-visit gap is discharged on the operational
tree, including the exact final classifier and its SAME decoder completion. -/
theorem fresh_simulator_start_implies_visit
    (H : Bytes → State) (n c : Nat)
    (sample : Nat → Fin n → Program Bytes State Public)
    (code : Fin n → Public → History → Program Bytes State (JointCall Tape))
    (provider : ChronologicalProviderFixed n c code)
    (drawn : DrawsObserver Tape) (nc pc : Nat → Fin n) (adv : Adversary)
    (D : LiteralByteProtocol.Decoder) (d : Decision)
    (whole : (Outcome × Bool) → List (LiteralTranscript.Message × LiteralTranscript.Challenge)) :
    let P := experiment D d (game sample code nc pc adv 0 [] [] 0 ⟨emptyTable,[],[]⟩)
    FreshSimulatorStart drawn whole (snapshot H P) → FreshVisitHit drawn whole (snapshot H P) := by
  intro P ⟨fresh,hit⟩
  have marked := (loggedHit_eq .simulator AspisRows40.FinalStarts.decFinal _ H P emptyTable).mp hit
  obtain ⟨v,member,site,selected,within,bad⟩ := operational_simulator_localization
    AspisRows40.FinalStarts.decFinal _ H n c sample code provider nc pc adv D d marked
  exact ⟨v,member,fresh v member,site,selected,within,bad⟩

/-- One kappa Q on the actual final-attached simulator-origin subevent.
No support, completeness or event-inclusion callback is assumed. -/
theorem operational_fresh_simulator_start_mass (iv : State) (Q n c : Nat)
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
    lazyMean (observe P) emptyTable (fun r => indicator (FreshSimulatorStart drawn whole r.2)) ≤
      BinCombinedMerkleCollision.kappa Q := by
  intro P budget decoder
  apply le_trans _ (operational_fresh_visit_mass iv Q n c sample S code provider law
    drawn path source nc pc adv D d whole budget decoder)
  apply AllAddressFiatShamir.lazyMean_mono_of_eval
  intro H
  apply indicator_mono
  rw [eval_observe]
  exact fresh_simulator_start_implies_visit H n c sample code provider drawn nc pc adv D d whole

#check @loggedHit_eq
#print axioms loggedHit_eq
#check @fresh_simulator_start_implies_visit
#print axioms fresh_simulator_start_implies_visit
#check @operational_fresh_simulator_start_mass
#print axioms operational_fresh_simulator_start_mass
end AspisRR.VisitTrace
end
