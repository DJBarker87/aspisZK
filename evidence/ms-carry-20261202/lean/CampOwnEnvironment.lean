import CampEnvironment
import AttProvider
import ProviderCapacity
import PinnedInstanceInterface

/-! Environment with the model verifier and the honest prover run on the
adversary's own (public, witness) inputs using the own-call coin seed and
an explicit own-prover wallet store. -/
set_option autoImplicit false
noncomputable section
open Classical
namespace ManySpend.CampOwn
open V1Close PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate62
open ManySpend.AdaptivePublic ManySpend.PublicProvider
local notation "Wire" => ManySpend.AttSampler.Wire

theorem queries_bind_done {Q A R S : Type} (H : Q → A) (p : HonestCall.Program Q A R) (f : R → S) :
    ManySpend.FiniteTree.queries H (p.bind fun r => .done (f r)) =
      ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.Program.bind, ManySpend.FiniteTree.queries, ih]

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool}

def environment (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder) :
    HonestCall.Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
      (PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint) where
  verify := fun pub =>
    (ManySpend.Camp.environment (Witness := ManySpend.Witness F)
      (Seed := PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint) D).verify pub.1
  ownProve := fun _ x w seed =>
    (ManySpend.convert
      (honestCallGuarded21
        (withCoins50
          (input pivot P.g P.base (protocolLayout P) P.words P.tower P.ext P.terminal P.domain P.queryPoint P.foldPoint
            P.earlyGuard P.traceGuard P.guard4 aw ae w x ownWallet.history)
          seed.realCoins)
        ownWallet.nonces)).bind fun r =>
      .done (ManySpend.AttProvider.nativeReply serialize x seed.realCoins r)
  contextStep := fun _ _ => ()

theorem verifyReads (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (pub : Wire) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment P aw ae serialize ownWallet D).verify pub) ≤ 1111 :=
  @ManySpend.Camp.verifyReads (ManySpend.Witness F)
    (PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint) D pub.1 H

theorem ownReads (P : PublicProtocol pivot F E)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ctx : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F)
    (seed : PublicProvider.S pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint)
    (H : Bytes → State) :
    ManySpend.FiniteTree.queries H ((environment P aw ae serialize ownWallet D).ownProve ctx pub w seed) ≤
      ManySpend.Capacity.providerReadCap := by
  change ManySpend.FiniteTree.queries H ((ManySpend.convert _).bind _) ≤ ManySpend.Capacity.providerReadCap
  rw [queries_bind_done, ManySpend.Camp.convert_queries]
  exact ManySpend.Capacity.native_read_envelope H _ _

end ManySpend.CampOwn
end
#print axioms ManySpend.CampOwn.queries_bind_done
#print axioms ManySpend.CampOwn.verifyReads
#print axioms ManySpend.CampOwn.ownReads
