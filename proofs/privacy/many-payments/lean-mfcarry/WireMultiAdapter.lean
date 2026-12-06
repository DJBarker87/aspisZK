import PublicNativeProvenance
import PublicAdapterRelation
import PublicStoreProvenance
import NativeOperationalJoin
import AdaptiveNativeFullReply
import V1PublicProtocol

noncomputable section
open Classical
namespace ManySpend.WireMulti
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames AspisV8R19.MemoizedProgramLaw
open HonestCall HonestCall.Rev2
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.LocalReservation ManySpend.NativeProvenance
open PTOP.AspisPrivacyCertificate62

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Generic output adapter for the payment-indexed many-spend provider.
Any wire view that projects from `CallResult21` on the native side and from
`Observation31 (PVSim.Causal.Publication × List (Bytes × State))` on the
simulated/observer side—and agrees on native and simulated draws—instantiates
the entire `WireMulti*` campaign and own-proving stack once. -/
structure OutputAdapter where
  Wire : Type
  publicationStatement : Wire → AspisRR.Public
  verifyPub : Wire → Option ManySpend2.AspisPublication.Publication
  nativeReply : PVSim.Causal.Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply Wire
  simReply : PVSim.Causal.Serializer8 → AspisRR.Public → PC50 →
    Observation31 (PVSim.Causal.Publication × List (Bytes × State)) → Reply Wire
  obsReply : PVSim.Causal.Serializer8 → AspisRR.Public →
    Observation31 (PVSim.Causal.Publication × List (Bytes × State)) → Reply Wire
  native_compat : ∀ {C D : Type} (s : CallInputs21 C D) (store : Store)
    (pc : PC50) (H : Hash) (serialize : Serializer8),
    nativeReply serialize s.publicInput pc
      (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)).2 =
    obsReply serialize s.publicInput
      (nativeEmitX62 (withCoins50 s pc) id H
        (eval (nativeLabelHash36s H) (guarded33 (withCoins50 s pc) store)))
  sim_compat : ∀ {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (P : PublicProtocol pivot F E)
    (v : PublicView) (pc : PC50) (pv : State)
    (tape : PublicSampler.Tape pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)
    (serialize : Serializer8),
    let obs := callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 v pc pv id tape
    simReply serialize v.publicInput pc obs = obsReply serialize v.publicInput obs

section GenericOps
variable (W : OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

/-- Generic native code: identical guarded execution and store update, parameterized
only by `W.nativeReply`. -/
def nativeCode (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (_ : Nat) (_ : Unit) (_ : Request) (x : AspisRR.Public)
    (w : Witness F) (pc : PC50) (st : WalletStore)
    (_ : S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Program Bytes State (Reply W.Wire × WalletStore) :=
  (convert (PVSim.Causal.record
    (honestCallGuarded21 (withCoins50
      (input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
        allocateWeights allocateEvaluation w x st.history) pc) st.nonces))).bind fun z =>
    .done (W.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store})

theorem nativeCode_run (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := W.Wire)
      (Ctx := Unit) (.code i)
      (nativeCode W pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize i () r x w pc st seed)).run H =
    let z := AspisV8R19.MemoizedProgramLaw.eval H
      (honestCallGuarded21 (withCoins50
        (input pivot g base layout words tower ext terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
          allocateWeights allocateEvaluation w x st.history) pc) st.nonces)
    ((W.nativeReply serialize x pc z.2, {(retainReads st z.1) with nonces := z.2.store}),
      z.1.map (fun qa => HonestCall.Entry.read (.code i) qa.1 qa.2)) := by
  exact OperationalJoin.run_receipt _ H (.code i) _

theorem nativeCode_owned (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (i : Nat) (r : Request) (x : AspisRR.Public) (w : Witness F)
    (pc : PC50) (st : WalletStore)
    (seed : S pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) :
    OwnedExtension (SelectedKeys pc) st.nonces
      (((HonestCall.lift (Public := AspisRR.Public) (Request := Request) (Publication := W.Wire)
        (Ctx := Unit) (.code i)
        (nativeCode W pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize i () r x w pc st seed)).run H).1.2.nonces) := by
  rw [nativeCode_run]
  exact guarded_extension _ pc st.nonces H

/-- Generic public simulator adapter result: identical `callDraw`, `outputReads62`,
and `callStore`, parameterized only by `W.simReply`. -/
def adapterResult (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    (Reply W.Wire × Patch Bytes State) × WalletStore :=
  let v := adapterView variant available x st
  let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape
  let ns := callStore pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 v pc dig id tape
  ((W.simReply serialize x pc obs, outputReads62 obs),
    {(retainReads st [(x.pubBytes, dig)]) with nonces := ns})

theorem adapterResult_visible (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).1 =
    let obs := callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape
    (W.simReply serialize x pc obs, outputReads62 obs) := rfl

theorem adapter_reply_patch_law (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (dig : State)
    (observe : Reply W.Wire × Patch Bytes State → Prop) :
    tapeExpect (seedExpect pivot g base words layout tower ext terminal queryPoint foldPoint)
      PTOP.CallLawPivot.K (fun tape => indicator
        (observe (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).1)) =
    simLaw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id
        (fun obs => observe (W.simReply serialize x pc obs, outputReads62 obs)) := by
  simp_rw [adapterResult_visible]
  exact callDraw_law pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id
    (fun obs => observe (W.simReply serialize x pc obs, outputReads62 obs))

theorem adapter_visible_same_at
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (hav : available x st = available x ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces) :
    (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).1 =
    (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig).1 := by
  have obs := callDraw_same_at pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) (adapterView variant available x ss)
    pc dig rfl rfl hav same id tape
  simp only [adapterResult_visible, obs]

theorem adapter_common_extension
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (hav : available x st = available x ss)
    (same : SameAt (SelectedKeys pc) st.nonces ss.nonces) :
    ∃ extra,
      (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2.nonces = st.nonces ++ extra ∧
      (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig).2.nonces = ss.nonces ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  exact callStore_common_extension pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) (adapterView variant available x ss)
    pc dig rfl rfl hav same id tape

theorem adapter_relation
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : Serializer8) (x : AspisRR.Public) (st ss : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State)
    (keys : State → Prop) (same : SameAt keys st.nonces ss.nonces)
    (used : ∀ n, SelectedKeys pc n → keys n)
    (hav : available x st = available x ss) :
    let left := adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig
    let right := adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x ss pc tape dig
    left.1 = right.1 ∧ SameAt keys left.2.nonces right.2.nonces := by
  dsimp only
  have selected := sameAt_mono same used
  refine ⟨adapter_visible_same_at W pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st ss pc tape dig hav selected, ?_⟩
  obtain ⟨extra, left, right, _⟩ := adapter_common_extension W pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 variant available serialize x st ss pc tape dig hav selected
  rw [left, right]
  exact sameAt_append_common keys st.nonces ss.nonces extra same

theorem adapterResult_reservations (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (serialize : PVSim.Causal.Serializer8) (x : AspisRR.Public) (st : WalletStore)
    (pc : PC50) (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint) (dig : State) :
    ∃ extra, (adapterResult W pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available serialize x st pc tape dig).2.nonces = st.nonces ++ extra ∧
      ∀ e ∈ extra, SelectedKeys pc e.2 := by
  exact callStore_extension pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 (adapterView variant available x st) pc dig id tape

end GenericOps
end ManySpend.WireMulti
end
