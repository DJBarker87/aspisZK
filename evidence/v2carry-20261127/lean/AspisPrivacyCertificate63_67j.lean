import AspisPrivacyCertificate63_67i

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeFactor38P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open PrivacyGame.Chain
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] guarded33 sim62 emit62
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem guarded_no_publication67 {C D : Type} (H : Hash) (s : CallInputs21 C D) (store : Store)
    (pass_added : ∀ challenges, s.publicCheck challenges = false) (attempt : Nat) (pub : Publication) :
    (eval H (honestCallGuarded21 s store)).2.outcome ≠ .published attempt pub := by
  unfold honestCallGuarded21
  split
  · exact call_no_publication67 H s pass_added 8 0 store attempt pub
  · simp only [eval,precheckFailure21]
    split <;> intro impossible_added <;> cases impossible_added

theorem emit_no_public_reads67 {C D Pi : Type} (s : CallInputs21 C D)
    (publish0 : Publication → Pi) (tr : Trace62) (r : CallResult21)
    (no_publication_added : ∀ attempt pub, r.outcome ≠ .published attempt pub) :
    outputReads62 (emit62 s publish0 (tr,r)) = [] := by
  unfold emit62
  cases outcome_added : r.outcome with
  | published attempt pub => exact False.elim (no_publication_added attempt pub outcome_added)
  | exhausted => rfl
  | invalidPublic => rfl
  | invalidVariant => rfl
  | terminal tag => rfl

/-- Nonpublication is inherited by the actual simulator at every joint
point. No trace fit, class, output, or construction premise is added. -/
theorem sim_no_public_reads67 {C D Pi : Type} (s0 : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (x : ↥(AD57 s0 store) → State) (u : J57 → State)
    (pass_added : ∀ challenges, s0.publicCheck challenges = false)
    (pi : PTOP.ComposeTerminal31P.Observation31 (Pi × List (Bytes × State)))
    (output_added : (sim62 s0 store publish0 (sharedHash62 s0 store x) u).2 = some pi) :
    outputReads62 pi = [] := by
  obtain ⟨r,run_added,raw_added⟩ := raw_position63 s0 store publish0 x u
  let s := withCoins50 s0 (jointCoins62 u)
  let S := S57 s0 store
  let ad := enc57 s0 store
  let sigma := sharedContext S x
  let H := hashOf38 S ad sigma r
  have full_run := pos_run_extended64 S ad sigma 28423216 (guarded33 s store)
    (fun i => u (.inl i)) r run_added
  have labelled_added := eval_hashOf38 S ad
    (fun i _ => extendPosition64 28423216 (fun t => u (.inl t)) i) sigma
    28423216 0 (guarded33 s store) (fun _ => none) r
    (by intro a ha v impossible_added; cases impossible_added) full_run
  have erased_added := erase_eval36s H (guarded33 s store)
  change eval (nativeLabelHash36s H) (guarded33 s store) = _ at labelled_added
  rw [labelled_added,erase_honest38] at erased_added
  have outcome_added : ∀ attempt pub, r.out.outcome ≠ .published attempt pub := by
    intro attempt pub
    have value_added := congrArg (fun z : List (Bytes × State) × CallResult21 => z.2.outcome) erased_added
    rw [← value_added]
    exact guarded_no_publication67 H s store pass_added attempt pub
  rw [raw_added] at output_added
  have pi_added := Option.some.inj output_added
  rw [← pi_added]
  exact emit_no_public_reads67 s publish0 _ r.out outcome_added

#print axioms guarded_no_publication67
#print axioms emit_no_public_reads67
#print axioms sim_no_public_reads67
end PTOP.AspisPrivacyCertificate62
