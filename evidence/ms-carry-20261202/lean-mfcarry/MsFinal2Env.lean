import WireMultiProvider
import WireMultiInstances
import AspisPublicationVerifier
import ProviderCapacity

/-! Parser-parameterized statement environment identical to `Join2.statementEnv`
when instantiated at `ManySpend2.AspisPublication.fullParser`, avoiding the
heavy `AspisPublicationLiteralParser` import so concrete instances stay below
`-M5000`. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal2

open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Pw" => ManySpend.Capacity.providerReadCap

private theorem convert_queries {R : Type} (H : Bytes → State)
    (p : AspisV8R19.MemoizedProgramLaw.Program Bytes State R) :
    ManySpend.FiniteTree.queries H (ManySpend.convert p) =
      (AspisV8R19.MemoizedProgramLaw.eval H p).1.length := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [ManySpend.convert, ManySpend.FiniteTree.queries,
      AspisV8R19.MemoizedProgramLaw.eval, List.length_cons, ih, Nat.add_comm]

private theorem queries_bind_done {Q A R S : Type} (H : Q → A)
    (p : HonestCall.Program Q A R) (f : R → S) :
    ManySpend.FiniteTree.queries H (p.bind fun r => .done (f r)) =
      ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.Program.bind, ManySpend.FiniteTree.queries, ih]

/-- Own-prover reply into `AttSampler.Wire` stripping the attempt index
(definitionally equal to `Join2.attOwnReplyNoCount`). -/
def attOwnReplyNoCount (serialize : Serializer8) (x : AspisRR.Public) (pc : PC50)
    (r : CallResult21) : Reply attAdapter.Wire :=
  match PublicProvider.nativeReply serialize x pc r with
  | some pub => some (pub, 0)
  | none => none

/-- Statement-dispatched environment parameterized by any `FullProofParser`.
At `parse = ManySpend2.AspisPublication.fullParser`, this is definitionally
equal to `Join2.statementEnv` (proved in `MsFinal2EnvEq.lean`). -/
def statementEnvWithParser (W : OutputAdapter) {F E : Type} [Field F] [Field E]
    [Fintype F] [Fintype E] {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire) :
    HonestCall.Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit
      (WireMulti.Seed rows) where
  verify := fun pub =>
    match W.verifyPub pub with
    | some p => ManySpend.convert (ManySpend2.AspisPublication.verifier D parse p)
    | none => .done false
  ownProve := fun _ x w seed =>
    match protoOf x with
    | some P =>
      (ManySpend.convert
        (honestCallGuarded21
          (withCoins50
            (input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal P.domain
              P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 aw ae w x ownWallet.history)
            seed.realCoins)
          ownWallet.nonces)).bind fun r =>
        .done (ownReply serialize x seed.realCoins r)
    | none => .done none
  contextStep := fun _ _ => ()

theorem statementEnvWithParser_verifyReads (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire)
    (pub : W.Wire) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H
      ((statementEnvWithParser W rows protoOf aw ae serialize ownWallet D parse ownReply).verify pub) ≤ 1111 := by
  cases h : W.verifyPub pub with
  | none =>
    simp only [statementEnvWithParser, h]
    exact Nat.zero_le _
  | some p =>
    simp only [statementEnvWithParser, h]
    rw [convert_queries]
    exact ManySpend2.AspisPublication.verifier_budget D parse H p

theorem statementEnvWithParser_ownReads (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (parse : ManySpend2.AspisPublication.FullProofParser)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire)
    (ctx : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F)
    (seed : WireMulti.Seed rows) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H
      ((statementEnvWithParser W rows protoOf aw ae serialize ownWallet D parse ownReply).ownProve
        ctx pub w seed) ≤ Pw := by
  dsimp only [statementEnvWithParser]
  cases protoOf pub with
  | none =>
    simp only [ManySpend.FiniteTree.queries]
    exact Nat.zero_le _
  | some P =>
    rw [queries_bind_done, convert_queries]
    exact ManySpend.Capacity.native_read_envelope H _ _

end ManySpend.MsFinal2
end
