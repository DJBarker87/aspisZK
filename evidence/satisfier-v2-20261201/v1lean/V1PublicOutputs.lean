import ComposeReplayXd
import V1PublicView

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



/-- Pull a fixed public gate along an explicitly supplied challenge reader. -/
def pullGates {A B : Type} (g : Gates32 B) (f : A → B) : Gates32 A :=
  ⟨g.extraMask9 ∘ f, g.distinctCircles ∘ f, g.queryAccepted ∘ f,
    g.traceGuard ∘ f, g.guard4 ∘ f⟩

def publicChallengeGates (early : List Q4 → Bool)
    (trace guard : PublicChallenges7 → Bool) : Gates32 Reader40 where
  extraMask9 r := early (unpack_public27 (decodeControl40 r).1).alpha
  distinctCircles r := decide ((decodeControl40 r).1.z0 ≠ (decodeControl40 r).1.z1)
  queryAccepted r := (decodeControl40 r).2
  traceGuard r := trace (unpack_public27 (decodeControl40 r).1)
  guard4 r := guard (unpack_public27 (decodeControl40 r).1)

theorem gates42_public {C D : Type} (s : CallInputs21 C D) (store : Store)
    (early : List Q4 → Bool) (trace guard : PublicChallenges7 → Bool)
    (hearly : s.arith4.extraMaskOk = early) (htrace : s.traceGuard = trace)
    (hguard : s.guard4 = guard) :
    gates42 s store = pullGates (publicChallengeGates early trace guard)
      (tcReader40 (guarded33 s store)) := by
  unfold gates42 sourceGates32 pullGates publicChallengeGates decodeTC40
  rw [hearly, htrace, hguard]
  rfl

section PublicOutputs
variable {F E : Type} [Field F] [Field E] [Fintype F]
  (g : Public F E (SemanticChallenges22 F) 10 64 22)
  (rep : Q4 ≃ₑ F) (ext : E5 ≃ₑ E)

def publicIssued (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (reader : Reader40) : Public F E (SemanticChallenges22 F) 10 64 22 :=
  issued40 (challengeOf22 g rep ext queryPoint foldPoint) (decodeControl40 reader)

theorem issued42_public (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    {C D : Type} (s : CallInputs21 C D) (store : Store) (tc : TCs42 s store) :
    issued42 g rep ext queryPoint foldPoint s store tc =
      publicIssued g rep ext queryPoint foldPoint (tcReader40 (guarded33 s store) tc) := rfl

/-- Public output core, taking reader values explicitly. The hard remaining
obligation is their common law, not a direct pre-column read in this function. -/
def publicPublish {Pi : Type} (v : PublicView) (publish0 : Publication → Pi) (pv nonce : State)
    (tc : Reader40) (tree : Block33 → Nat → State)
    (fields : URecord F 22 × V F E 10 64 22) : Pi × List (Bytes × State) :=
  let p := pubOf50 g rep ext (decodePublic40 tc).queries tree (injectU fields.1 + fields.2.2)
  (publish0 p, replayLogX v.publicInput p v.variant pv nonce tc tree)

theorem publishX_public {C D Pi : Type} (s : CallInputs21 C D) (store : Store)
    (publish0 : Publication → Pi) (pv nonce : State)
    (cu : TCs42 s store × (URecord F 22 × V F E 10 64 22))
    (tr : TRIndex33 (guarded33 s store) → State) :
    publishX g rep ext s store publish0 pv nonce cu tr =
      publicPublish g rep ext (pubView s store) publish0 pv nonce
        (tcReader40 (guarded33 s store) cu.1) (trAt50 s store tr) cu.2 := rfl

end PublicOutputs
set_option pp.fullNames true
#print axioms gates42_public
#print axioms issued42_public
#print axioms publishX_public
end V1Close
end
