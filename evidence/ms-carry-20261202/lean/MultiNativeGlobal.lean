import MultiNativeReply
import AdaptiveNativeCodeUnfold
import AspisReachableCarrier
import NativeReceiptOracleCongr

/-! The native wire reply on an arbitrary complete byte oracle. The candidate
record is never restated through its constructor: the abstract receipt
congruence is instantiated at the candidate's own guarded program, exactly as
nativeCode_reply instantiates the labelled receipt join. -/
noncomputable section
open Classical
namespace ManySpend.MultiFullPublication
open V1Close ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.AdaptivePublic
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
variable (P : I → PublicProtocol pivot F E)
    (aw : I → OpeningMaterial21 → E5 → Bool) (ae : I → Vector5 256 → Bool)
    (w : I → ManySpend.Witness F) (x : I → AspisRR.Public) (st : I → WalletStore)
set_option hygiene false in
local notation "a" => fun i => candidateData (P i) (aw i) (ae i) (w i) (x i) (st i)

/-- Byte value of the union inclusion, proved through the constructor so the
kernel never compares the two different subtype predicates (AD57 versus the
address union), whose unfolding is the enormous concrete read envelope. -/
theorem addressIn_val (i : I) (b : ↥(AD57 (a i).s (a i).store)) :
    (addressIn a i b).val = b.val := by
  unfold PTOP.AspisPrivacyCertificate62.AdaptiveAspis.addressIn
  exact Subtype.coe_mk _ _

/-- The common carrier binds to the actual nativeCode implementation, retaining
the family witness, attempt data and pre-call store used by the cut. -/
theorem nativeCode_reply (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
      (P i).queryPoint (P i).foldPoint) (h : AU a → State) :
    let H := fun b => h (addressIn a i (enc57 (a i).s (a i).store b))
    let z := eval (nativeLabelHash36s H) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
      reply P a serialize (x i) (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) H z) := by
  dsimp only
  rw [FullPublication.code_unfold (P i) (aw i) (ae i) w x st serialize i ordinal r pc seed]
  have core := OperationalJoin.labelled_receipt_join
    (withCoins50 (a i).s pc) (a i).store
    (fun b => h (addressIn a i (enc57 (a i).s (a i).store b))) (.code ordinal)
    (fun z => (nativeReply serialize (x i) pc z.2,
      {(retainReads (st i) z.1) with nonces := z.2.store}))
    (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
  have result := congrArg (fun z => z.1.1) core
  exact result.trans (native_reply P a serialize i pc h).symm


/-- Arbitrary complete oracle H versus its candidate-table reindexing: equal
native receipts, because they agree on every native read address. -/
theorem global_code (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
      (P i).queryPoint (P i).foldPoint) (H : Bytes → State) :
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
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
    (fun z => (nativeReply serialize (x i) pc z.2,
      {(retainReads (st i) z.1) with nonces := z.2.store}))
    same (Public := AspisRR.Public) (Request := ManySpend.Request) (Publication := Wire) (Ctx := Unit)
  exact (congrArg (fun z => z.1.1) (FullPublication.code_unfold (P i) (aw i) (ae i) w x st serialize i ordinal r pc seed H)).trans
    ((congrArg (fun z => z.1.1) core).trans
      (congrArg (fun z => z.1.1) (FullPublication.code_unfold (P i) (aw i) (ae i) w x st serialize i ordinal r pc seed
        (fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))))).symm)

/-- The analytic native observation has the actual native wire reply on an
arbitrary complete byte oracle. Reindexing agrees on all native reads; the
outside oracle is neither changed nor given a new distribution. -/
theorem nativeCode_reply_global (serialize : Serializer8) (i : I) (ordinal : Nat) (r : ManySpend.Request)
    (pc : PC50) (seed : S pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
      (P i).queryPoint (P i).foldPoint) (H : Bytes → State) :
    let K := fun b => (fun q : AU a => H q.val) (addressIn a i (enc57 (a i).s (a i).store b))
    let z := eval (nativeLabelHash36s K) (guarded33 (withCoins50 (a i).s pc) (a i).store)
    ((HonestCall.lift (Public := AspisRR.Public) (Request := ManySpend.Request)
      (Publication := Wire) (Ctx := Unit) (.code ordinal)
      (nativeCode pivot (P i).g (P i).base (P i).words (protocolLayout (P i)) (P i).tower (P i).ext (P i).terminal
        (P i).queryPoint (P i).foldPoint (P i).earlyGuard (P i).traceGuard (P i).guard4 (P i).domain (aw i) (ae i) serialize
        ordinal () r (x i) (w i) pc (st i) seed)).run H).1.1 =
      reply P a serialize (x i) (nativeEmitX62 (withCoins50 (a i).s pc) (encode P a) K z) :=
  (global_code P aw ae w x st serialize i ordinal r pc seed H).trans
    (nativeCode_reply P aw ae w x st serialize i ordinal r pc seed (fun q => H q.val))

end ManySpend.MultiFullPublication
end
#print axioms ManySpend.MultiFullPublication.global_code
#print axioms ManySpend.MultiFullPublication.nativeCode_reply_global
#print axioms ManySpend.MultiFullPublication.addressIn_val

#print axioms ManySpend.MultiFullPublication.nativeCode_reply
