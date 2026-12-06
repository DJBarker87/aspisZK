import V1BaselinePublic
import V1AnchorTransport
import V1PublicProtocol
import V1NativeSupported
import V1RawUnionDefs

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
attribute [-instance] Subtype.instDecidableEq
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
attribute [local irreducible] PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
local infix:25 " ≃ₑ " => _root_.Equiv



open PTOP.ComposeCheckZero
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.AspisPrivacyCertificate62 PTOP.ComposeFinal53 PTOP.ComposeFinal52P PTOP.CallLaw31V
attribute [local irreducible] layout25 withCoins50
attribute [local irreducible] replayLogX publishX pubOf50 Finset.univ callExpectation


open PTOP.AspisPrivacyCertificate62.AdaptiveAspis

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

/-- Full semantic publications occurring in an observation, without field erasure. -/
def publicPublicationsOf (o : RawObservation Publication) : Finset Publication :=
  match o with
  | .inr (some (_, (p, _))) => {p}
  | _ => ∅

def publicEmptyPublication : Publication := ⟨(0,0,0),[],[],[]⟩

def simulatorPublicationSupport (P : PublicProtocol pivot F E) (v : PublicView) : Finset Publication :=
  (Finset.univ : Finset (ReplayTC → State)).biUnion (fun t =>
    (Finset.univ : Finset ((PublicTR (decodePublic40 (publicTCReader t)).queries → State) ×
      (URecord F 22 × V F E 10 64 22))).image (fun z =>
      (publicPublication P.g (canonicalRep22 P.base P.words P.tower) P.ext v id zero zero
        (publicTCReader t) z.2 z.1).1))

/-- Finite support covers all canonical witnesses, every real output and every
raw simulator publisher value. Its arguments contain no chosen witness. -/
def publicFullSupport (P : PublicProtocol pivot F E) (v : PublicView) : Finset Publication :=
  insert publicEmptyPublication
    ((AdaptiveAspis.observationUnion (publicFamily P v) id).biUnion publicPublicationsOf ∪
      simulatorPublicationSupport P v)

abbrev PublicFullPublication (P : PublicProtocol pivot F E) (v : PublicView) := ↥(publicFullSupport P v)

def publicFullPublish (P : PublicProtocol pivot F E) (v : PublicView) (p : Publication) :
    PublicFullPublication P v :=
  if hp : p ∈ publicFullSupport P v then ⟨p,hp⟩ else
    ⟨publicEmptyPublication,by unfold publicFullSupport; exact Finset.mem_insert_self _ _⟩

theorem publicFullPublish_decode (P : PublicProtocol pivot F E) (v : PublicView) (p : Publication)
    (hp : p ∈ publicFullSupport P v) : (publicFullPublish P v p).val = p := by
  simp only [publicFullPublish,dif_pos hp]

attribute [local irreducible] publicPublication publicTRPositions publicTCReader

theorem simulator_publication_decodes (P : PublicProtocol pivot F E) (v : PublicView)
    (pv nonce : State) (t : ReplayTC → State)
    (tr : PublicTR (decodePublic40 (publicTCReader t)).queries → State)
    (fields : URecord F 22 × V F E 10 64 22) :
    let p := (publicPublication P.g (canonicalRep22 P.base P.words P.tower) P.ext v id pv nonce
      (publicTCReader t) fields tr).1
    (publicFullPublish P v p).val = p := by
  apply publicFullPublish_decode
  unfold publicFullSupport
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  unfold simulatorPublicationSupport
  apply Finset.mem_biUnion.mpr
  refine ⟨t,Finset.mem_univ _,Finset.mem_image.mpr ⟨(tr,fields),Finset.mem_univ _,?_⟩⟩
  unfold publicPublication publicPublish
  rfl

theorem public_observation_publication_decodes (P : PublicProtocol pivot F E) (v : PublicView)
    (pre : Columns F 10) (k : Fin 8) (p : Publication) (log : List (Bytes × State))
    (h : (.inr (some (k,(p,log))) : RawObservation Publication) ∈
      observationSupport62 (publicFamily P v pre).s (publicFamily P v pre).store id) :
    (publicFullPublish P v p).val = p := by
  apply publicFullPublish_decode
  unfold publicFullSupport
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨.inr (some (k,(p,log))),?_,Finset.mem_singleton_self p⟩
  exact AdaptiveAspis.observation_mem (publicFamily P v) id pre _ h

#print axioms publicFullPublish_decode
#print axioms simulator_publication_decodes
#print axioms public_observation_publication_decodes
end V1Close
end
