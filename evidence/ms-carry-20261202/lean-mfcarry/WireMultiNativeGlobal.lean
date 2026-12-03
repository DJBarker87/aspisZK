import WireMultiReply
import AspisReachableCarrier
import NativeReceiptOracleCongr

noncomputable section
open Classical
namespace ManySpend.WireMulti.FullPub
open V1Close ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.WireMulti
open ManySpend.MultiFullPublication (encode)
open ManySpend.FullPublication (mapRaw)
open PVSim.Causal PVSim.Prelude
open PTOP.AspisPrivacyCertificate62 PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw AspisV8R19.DuplexFrames

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [-instance] Subtype.instDecidableEq
attribute [local irreducible] Finset.univ guarded33 withCoins50 honestCallGuarded21

variable (W : OutputAdapter)
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {I : Type} [Fintype I] [Nonempty I]
variable (P : I → PublicProtocol pivot F E)
    (aw : I → OpeningMaterial21 → E5 → Bool)
    (ae : I → Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore)

set_option hygiene false in
local notation "a" => fun i =>
  ManySpend.AdaptivePublic.candidateData (P i) (aw i) (ae i) (w i) (x i) (st i)

theorem addressIn_val (i : I) (b : ↥(AD57 (a i).s (a i).store)) :
    (addressIn a i b).val = b.val := by
  unfold PTOP.AspisPrivacyCertificate62.AdaptiveAspis.addressIn
  exact Subtype.coe_mk _ _

private theorem code_unfold (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i))
      (P i).tower (P i).ext (P i).terminal (P i).queryPoint (P i).foldPoint) (H : Bytes → State) :
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode W pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H =
    (HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Ctx := Unit) (.code ordinal)
      ((ManySpend.convert (PVSim.Causal.record
        (honestCallGuarded21 (withCoins50 (a i).s pc) (a i).store))).bind fun z =>
        .done (W.nativeReply serialize (x i) pc z.2,
          {(retainReads (st i) z.1) with nonces := z.2.store}))).run H := rfl

theorem nativeCode_reply (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
      (P i).queryPoint (P i).foldPoint) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let z := eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode W pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
      reply W P a serialize (x i) (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) H z) := by
  dsimp only
  rw [code_unfold W P aw ae w x st serialize i ordinal r pc seed]
  have core := OperationalJoin.labelled_receipt_join
    (withCoins50 (a i).s pc) (a i).store
    (fun b => h (addressIn a i (enc57 (a i).s (a i).store b))) (.code ordinal)
    (fun z => (W.nativeReply serialize (x i) pc z.2,
      {(retainReads (st i) z.1) with nonces := z.2.store}))
    (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := W.Wire) (Ctx := Unit)
  have result := congrArg (fun z => z.1.1) core
  exact result.trans (native_reply W P a serialize i pc h).symm

theorem global_code (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
      (P i).queryPoint (P i).foldPoint) (H : Bytes → State) :
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode W pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode W pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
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
    (fun z => (W.nativeReply serialize (x i) pc z.2,
      {(retainReads (st i) z.1) with nonces := z.2.store}))
    same (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := W.Wire) (Ctx := Unit)
  exact (congrArg (fun z => z.1.1) (code_unfold W P aw ae w x st serialize i ordinal r pc seed H)).trans
    ((congrArg (fun z => z.1.1) core).trans
      (congrArg (fun z => z.1.1) (code_unfold W P aw ae w x st serialize i ordinal r pc seed
        (fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))))).symm)

theorem nativeCode_reply_global (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
      (P i).queryPoint (P i).foldPoint) (H : Bytes → State) :
    let K := fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))
    let z := eval (nativeLabelHash36s K) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := W.Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode W pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
      reply W P a serialize (x i) (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) K z) :=
  (global_code W P aw ae w x st serialize i ordinal r pc seed H).trans
    (nativeCode_reply W P aw ae w x st serialize i ordinal r pc seed (fun q => H q.val))

end ManySpend.WireMulti.FullPub
end
