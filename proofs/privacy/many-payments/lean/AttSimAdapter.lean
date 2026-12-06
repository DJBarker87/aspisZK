import PublicSimAdapter
import PublicCallSampler
import ManySpendInstance
import AspisPublicationRecord
import HonestCallProgrammed

noncomputable section
open Classical
namespace ManySpend.AttSampler
open ManySpend.PublicSampler
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)




open HonestCall HonestCall.Rev2
open PTOP.AspisPrivacyCertificate62

/-- The native index is a Nat; reachable successful indices are below CallLawPivot.K.
It is zero based, so the public attempt count on success is index + 1. -/
abbrev Wire := ManySpend2.AspisPublication.Publication × Nat

/-- Verifier-consumed wire record, including the published nonce key. It is
computed from the same successful attempt as the proof and replay. -/
def wireReply (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (pc : PC50) :
    Observation31 (PVSim.Causal.Publication × List (Bytes × State)) →
      Reply Wire
  | .inr (some (i,p)) => some (ManySpend2.AspisPublication.wire serialize x p.1 (publicCoins pc i.val).1, i.val)
  | _ => none

/-- The public-only programmed simulator's complete retained state and patches.
Only the public anchor is asked of the shared oracle. Patch installation is
performed by the existing interface before reply release. -/
def adapterResult (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :=
  let v := adapterView variant available x st
  let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape
  let ns := callStore pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape
  ((wireReply serialize x pc obs,outputReads62 obs),
    {(retainReads st [(x.pubBytes,dig)]) with nonces := ns})

def simulateP (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) :
    ProgPhases AspisRR.Public Request Wire Bytes State Unit WalletStore
      (PC50 × Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
      (PC50 × Tape pivot g base words layout tower ext terminal queryPoint foldPoint) where
  sampler := fun _ _ _ _ st seed => .done (seed,st)
  code := fun _ _ _ x sample st _ => .ask x.pubBytes (fun dig => .done
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st sample.1 sample.2 dig))

/-- Pure receipt projection, with the retrying draw and hidden store opaque. -/
theorem adapterResult_visible (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).1 =
    let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape
    (wireReply serialize x pc obs,outputReads62 obs) := rfl

#print axioms adapterResult_visible

/-- Exact JOINT reply/patch law; the predicate may correlate every byte of
both. This does not claim a joint native-baseline law of the hidden store. -/
theorem adapter_reply_patch_law (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (dig : State)
    (observe : Reply Wire × Patch Bytes State → Prop) :
    tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
      PTOP.CallLawPivot.K (fun tape => indicator
        (observe (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).1)) =
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id
        (fun obs => observe (wireReply serialize x pc obs,outputReads62 obs)) := by
  simp_rw [adapterResult_visible]
  exact callDraw_law pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id
    (fun obs => observe (wireReply serialize x pc obs,outputReads62 obs))

/-- Forgetting the index recovers the old reply on every raw input. -/
theorem wireReply_forget (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public)
    (pc : PC50) (obs : Observation31 (PVSim.Causal.Publication × List (Bytes × State))) :
    (wireReply serialize x pc obs).map Prod.fst =
      ManySpend.PublicSampler.wireReply serialize x pc obs := by
  cases obs with
  | inl tag => rfl
  | inr op => cases op <;> rfl

/-- Forgetting only the reply index leaves the entire patch and retained-store
receipt exactly equal to the original adapter. -/
theorem adapterResult_forget (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    let z := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig
    ((z.1.1.map Prod.fst,z.1.2),z.2) =
      ManySpend.PublicSampler.adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x st pc tape dig := by
  dsimp only [adapterResult, ManySpend.PublicSampler.adapterResult]
  rw [wireReply_forget]

end Simulator
end ManySpend.AttSampler
end
#print axioms ManySpend.AttSampler.adapter_reply_patch_law

#print axioms ManySpend.AttSampler.wireReply_forget
#print axioms ManySpend.AttSampler.adapterResult_forget
