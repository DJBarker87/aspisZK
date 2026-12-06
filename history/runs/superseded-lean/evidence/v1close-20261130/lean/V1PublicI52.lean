import V1WitnessCall
import V1PublicCarriers
import ComposeFinal52cP

noncomputable section
open Classical
open scoped BigOperators
namespace V1Close
open PTOP PTOP.ComposeReplayX
variable (pivot : Fin 10 → Bool)
open PTOP.ComposeReadback50P PTOP.ComposeSeparation36sP PTOP.ComposeFactor37P PTOP.ComposeFactor38P PTOP.ComposeFactor39P
open PTOP.ComposeChallenge40P PTOP.ComposeStagedMatch41P PTOP.ComposeInstance42P PTOP.ComposeInstance43P
open PTOP.ComposeInstance44P PTOP.ComposeReadback47P PTOP.ComposeReadback49P PTOP.ComposeReadback49cP
open ComposeWidths35P ComposeSeparation34P ComposeFactor33P ComposeCollision30P
open ComposeMemo29P ComposeTerminal31P ComposeStaged32P ComposeObligations26P
open ComposeArithmetic22P ComposeArithmetic25P ComposeArithmetic27P ComposeSplit28P
open ProtocolRecords EarlyRows LateRowsPivot TypedSpecPivot SpecAttemptPivot FoldCoset
open ComposeArithmetic17P ComposeArithmetic18P ComposeArithmetic23P ComposeArithmetic24P LinkModel LinkModelPivot
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude PVSim.PreludeJoin
open PTOP.SpecAttempt (Public)
open PVSim.Round23 PVSim.Round23.Provenance PVSim.ConsumerBridge
open PrivacyGame PrivacyGame.Chain TypedAssemblyPivot CausalWitness20P T1AssemblyPivot CallLawPivot
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeFinal52P PTOP.AspisPrivacyCertificate57cP


/-- A finite witness universe needs only pre columns. Raw witness bytes and
coins are normalized away by exact source equalities below. -/
def canonicalCall {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  replaceData (eraseWitnessCall s) (normalizeData (eraseWitnessCall s).data)

theorem canonicalCall_guarded {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (pc : PTOP.AspisPrivacyCertificate50P.PC50) (st : Store) :
    guarded33 (PTOP.AspisPrivacyCertificate50P.withCoins50 (canonicalCall s) pc) st =
      guarded33 (PTOP.AspisPrivacyCertificate50P.withCoins50 s pc) st := by
  rw [canonicalCall, normalized_withCoins_guarded]
  exact guarded33_eraseWitness _ (byteWitnessSafe_withCoins s hs pc) st

theorem canonicalCall_source {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (pc : PTOP.AspisPrivacyCertificate50P.PC50) (st : Store) :
    honestCallGuarded21 (PTOP.AspisPrivacyCertificate50P.withCoins50 (canonicalCall s) pc) st =
      honestCallGuarded21 (PTOP.AspisPrivacyCertificate50P.withCoins50 s pc) st := by
  have h := congrArg erase33 (canonicalCall_guarded s hs pc st)
  simpa only [erase_guarded33, guarded_fallback32] using h

theorem canonicalCall_addresses {C D : Type} (s : CallInputs21 C D)
    (hs : ByteWitnessSafe s) (st : Store) : AD57 (canonicalCall s) st = AD57 s st := by
  simp only [AD57, ADrest57, canonicalCall_source s hs]
  rfl

/-- The placeholder encoder is overwritten by I52 before it can be used. -/
def publicAttemptData (v : PublicView) : Nat → AttemptData := fun k =>
  ⟨2,[],(0,fun _ => (0,0)),fun _ _ _ _ => ⟨List.replicate 480 0, by simp⟩,
    v.walletLocal.available k,[]⟩

section Installed
variable {F E : Type} [Field F] [Field E]
  (g : Public F E (SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
  (words : CanonicalWords18 base) (tower : TowerBasis base) (ext : E5 ≃ₑ E)
  (index : Nat) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
  (domain queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
  (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Protocol parameters are fixed before v and pre. Allocation callbacks are
fixed true, exactly as required by the existing headline's totality premises.
The only witness argument is the finite column array. -/
def publicI52 (v : PublicView) (pre : Columns F 10) :
    CallInputs21 (ArithmeticColumns23 F) (Columns F 10) :=
  I52 pivot g base layout words tower ext pre index variant terminal
    (publicAttemptData v) v.publicInput v.walletLocal.history domain queryPoint foldPoint
    earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true)

theorem installed_byteWitnessSafe (pre : Columns F 10) (data : Nat → AttemptData)
    (publicInput : AspisRR.Public) (history : AspisRR.History)
    (allocateWeights : OpeningMaterial21 → E5 → Bool) (allocateEvaluation : Vector5 256 → Bool)
    (htotal : ∀ m k, allocateWeights m k = true) :
    ByteWitnessSafe (I52 pivot g base layout words tower ext pre index variant terminal
      data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
      allocateWeights allocateEvaluation) := by
  constructor
  · intro k; rfl
  · intro m; rfl
  · intro m; rfl
  · intro q m; rfl
  · intro m k
    change (if allocateWeights (eraseOpening21Witness m) k then _ else none) =
      (if allocateWeights m k then _ else none)
    rw [htotal, htotal]
    rfl

theorem publicI52_publicInput (v : PublicView) (pre : Columns F 10) :
    (publicI52 pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4 v pre).publicInput = v.publicInput := rfl

theorem publicI52_canonical (pre : Columns F 10) (data : Nat → AttemptData)
    (publicInput : AspisRR.Public) (history : AspisRR.History) (st : Store) :
    publicI52 pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4
      (pubView (I52 pivot g base layout words tower ext pre index variant terminal data publicInput history
        domain queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true)) st) pre =
    canonicalCall (I52 pivot g base layout words tower ext pre index variant terminal data publicInput history
        domain queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true)) := rfl

/-- Exact carrier equality for normalization of ONE selected witness. This is
not equality of the address carriers of two different pre arrays. -/
theorem publicI52_addresses (pre : Columns F 10) (data : Nat → AttemptData)
    (publicInput : AspisRR.Public) (history : AspisRR.History) (st : Store) :
    AD57 (publicI52 pivot g base layout words tower ext index variant terminal domain queryPoint foldPoint
      earlyGuard traceGuard guard4
      (pubView (I52 pivot g base layout words tower ext pre index variant terminal data publicInput history
        domain queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true)) st) pre) st =
    AD57 (I52 pivot g base layout words tower ext pre index variant terminal data publicInput history
        domain queryPoint foldPoint earlyGuard traceGuard guard4 (fun _ _ => true) (fun _ => true)) st := by
  rw [publicI52_canonical]
  apply canonicalCall_addresses
  exact installed_byteWitnessSafe pivot g base layout words tower ext index variant terminal domain queryPoint
    foldPoint earlyGuard traceGuard guard4 pre data publicInput history _ _ (fun _ _ => rfl)

end Installed
#print axioms canonicalCall_guarded
#print axioms canonicalCall_source
#print axioms canonicalCall_addresses
#print axioms installed_byteWitnessSafe
#print axioms publicI52_publicInput
#print axioms publicI52_canonical
#print axioms publicI52_addresses
end V1Close
end
