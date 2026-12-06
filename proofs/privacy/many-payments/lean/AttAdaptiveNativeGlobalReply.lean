/- Attempt-count port of AdaptiveNativeGlobalReply.lean at b9abdd62844.
Source SHA-256: fde76cf169860cd83e869d936f633d645d2ebddb361c405a5c33b0e23589ac0e.
Generic law, sampler and analytic bounds are imported unchanged. -/
import AttProvider
import AttObservation
import AdaptiveNativeGlobalReply
import AttAdaptiveNativeCodeUnfold
import AdaptiveNativeCodeUnfold
import AspisReachableCarrier
import NativeReceiptOracleCongr

/-! The native wire reply on an arbitrary complete byte oracle. The candidate
record is never restated through its constructor: the abstract receipt
congruence is instantiated at the candidate's own guarded program, exactly as
nativeCode_reply instantiates the labelled receipt join. -/
noncomputable section
open Classical
namespace ManySpend.AttFullPublication
open ManySpend.FullPublication hiding addressIn_val code_unfold global_code nativeCode_reply nativeCode_reply_global native_decode native_map native_reply reply
open ManySpend.AttFullPublication
open V1Close   ManySpend.AdaptivePublic
open ManySpend.PublicSampler hiding adapterResult adapterResult_visible adapter_reply_patch_law callDraw_wire_observed observedWireReply simulateP wireReply
open ManySpend.AttSampler
open ManySpend.PublicProvider hiding adapterView_eq_native nativeCode nativeCode_run nativeReply native_wire_observed provider provider_coherent publicPhases
open ManySpend.AttProvider
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames
set_option autoImplicit false
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ guarded33 withCoins50 honestCallGuarded21 nativeCode
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore)
set_option hygiene false in
local notation "a" => fun i => candidateData P aw ae (w i) (x i) (st i)

/-- Byte value of the union inclusion, proved through the constructor so the
kernel never compares the two different subtype predicates (AD57 versus the
address union), whose unfolding is the enormous concrete read envelope. -/
theorem addressIn_val (i : I) (b : ↥(AD57 (a i).s (a i).store)) :
    (addressIn a i b).val = b.val := by
  unfold PTOP.AspisPrivacyCertificate62.AdaptiveAspis.addressIn
  exact Subtype.coe_mk _ _

/-- Arbitrary complete oracle H versus its candidate-table reindexing: equal
native receipts, because they agree on every native read address. -/
theorem global_code (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint) (H : Bytes → State) :
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run
      (fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b)))).1.1 := by
  have agree : ∀ q ∈ AD57 (a i).s (a i).store,
      H q = (fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))) q := by
    intro q hq
    show H q = H (addressIn a i (enc57 (a i).s (a i).store q)).val
    rw [addressIn_val P aw ae w x st i, enc57_val (a i).s (a i).store q hq]
  have same := ReachableCarrier.native_eval_congr (a i).s (a i).store pc H _ agree
  have core := OperationalJoin.receipt_oracle_congr
    (honestCallGuarded21 (withCoins50 (a i).s pc) (a i).store) H _ (.code ordinal)
    (fun z => (nativeReply serialize (x i) pc z.2,
      {(retainReads (st i) z.1) with nonces := z.2.store}))
    same (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit)
  exact (congrArg (fun z => z.1.1) (code_unfold P aw ae w x st serialize i ordinal r pc seed H)).trans
    ((congrArg (fun z => z.1.1) core).trans
      (congrArg (fun z => z.1.1) (code_unfold P aw ae w x st serialize i ordinal r pc seed
        (fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))))).symm)

/-- The analytic native observation has the actual native wire reply on an
arbitrary complete byte oracle. Reindexing agrees on all native reads; the
outside oracle is neither changed nor given a new distribution. -/
theorem nativeCode_reply_global (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint) (H : Bytes → State) :
    let K := fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))
    let z := eval (nativeLabelHash36s K) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := ManySpend.AttSampler.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 P.domain aw ae serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
      reply P a serialize (x i) (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) K z) :=
  (global_code P aw ae w x st serialize i ordinal r pc seed H).trans
    (nativeCode_reply P aw ae w x st serialize i ordinal r pc seed (fun q => H q.val))

end ManySpend.AttFullPublication
end
#print axioms ManySpend.AttFullPublication.global_code
#print axioms ManySpend.AttFullPublication.nativeCode_reply_global
#print axioms ManySpend.AttFullPublication.addressIn_val
