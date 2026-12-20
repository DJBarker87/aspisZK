import F2MorningPreparedPageDriver
import F2MorningProbePublicFace
import F2MorningSimulatorReady

/-! The actual first-contact reduction can use a provider built solely
from reconstructed protocol tags, routing and fixed public readiness. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace AspisE2E.F2Morning.Probe

open HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame AspisRR.Indep
open ManySpend ManySpend.Multi ManySpend.PublicSampler
open PTOP.AspisPrivacyCertificate50P (PC50)
open AspisV8R19.DuplexFrames (Bytes)
open AspisV8R19.SourceDuplexStep (State)
open PVSim.Causal
open V1Close (PublicProtocol)
open AspisE2E.F2Count AspisE2E.F2Reduction

private abbrev Pub := ManySpend2.AspisPublication.Publication

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}

private def dummyWitness (x0 : AspisRR.Public) (st : WalletStore) : ManySpend.Witness K :=
  ⟨fun _ _ => 0, 0, .privateTransfer,
    V1Close.publicAttemptData (adapterView (fun _ => 2) (fun _ _ _ _ => false) x0 st)⟩

/-- The real proving phases are unused by the counted simulated replay.
Their dummy values are fixed from public data. -/
def preparedProvider (P : Fin m → PublicProtocol pivot K E) (entry : Nat → Fin m)
    (admit : Request → Bool) (ready : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore) :
    ProgProvider Unit AspisRR.Public (ManySpend.Witness K) Request Pub Bytes State Unit
      WalletStore WalletStore (Multi.TableSeed P) PC50 (PC50 × ∀ j, Multi.TapeFor P j) where
  base := {
    publicOf := fun _ _ r => r.publicInput
    allowed := fun _ r => admit r = true
    allowedDecidable := fun _ _ => inferInstance
    wellFormed := fun _ => True
    relation := fun _ _ => True
    relationDecidable := fun _ _ => isTrue trivial
    fixedFamily := fun _ _ => True
    witnessFor := fun _ _ _ => dummyWitness x0 simInitial
    witnessFromFamily := fun _ _ _ _ => trivial
    allowedWellFormed := fun _ _ _ _ => trivial
    allowedWitness := fun _ _ _ _ => trivial
    witnessValid := fun _ _ => True
    allocationTotal := fun _ _ => True
    witnessValid_added := fun _ _ _ _ => trivial
    allocation_total_added := fun _ _ _ => trivial
    observeRead := ManySpend.observeRead
    simObserveRead := ManySpend.observeRead
    initial := initial
    simInitial := simInitial
    sampler := fun _ _ _ _ st seed => .done (seed.simCoins,st)
    code := fun _ _ _ _ _ _ st _ => .done (none,st)
    simulate := ⟨fun _ _ _ _ ss sc => .done ((sc.simCoins,sc.tapes),ss),
      fun _ _ _ _ _ ss _ => .done (none,ss)⟩
    publicationStatement := ManySpend2.AspisPublication.Publication.statement
    cost := fun _ => ⟨0,0⟩
    charges := fun _ => ⟨0,0,0,0,0,0,0⟩ }
  simulateP := ⟨fun _ _ _ _ ss sc => .done ((sc.simCoins,sc.tapes),ss),
    fun _ _ r x s ss _ => publicCode (P (entry r.note)) (fun _ => ready) serialize x ss
      s.1 (s.2 (entry r.note))⟩
  exposed := fun _ => []

def preparedPublicAnswers (admit : Request → Bool) : Unit × Request → Option AspisRR.Public :=
  fun p => if admit p.2 then some p.2.publicInput else none

theorem preparedProvider_publicOracle (P : Fin m → PublicProtocol pivot K E)
    (entry : Nat → Fin m) (admit : Request → Bool) (ready : Nat → Fin 16 → Bool) (serialize : Serializer8)
    (x0 : AspisRR.Public) (initial simInitial : WalletStore) :
    Function.uncurry (pubOracle (preparedProvider P entry admit ready serialize x0 initial simInitial).base ()) =
      preparedPublicAnswers admit := by
  funext q
  rcases q with ⟨⟨⟩,r⟩
  cases h : admit r <;> simp [pubOracle, preparedProvider, preparedPublicAnswers, h]

#print axioms preparedProvider_publicOracle
end AspisE2E.F2Morning.Probe
