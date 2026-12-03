import WireMultiProvider
import WireMultiInstances
import CampEnvironment
import ProviderCapacity

/-! Generic statement-dispatched own-prover environment over any
`WireMulti.OutputAdapter`, parameterized by an arbitrary partial protocol map
`protoOf : AspisRR.Public → Option (PublicProtocol pivot F E)` and an explicit
`ownReply` projection. For `attAdapter`, `attOwnReplyNoCount` pairs the
attempt-free publication with constant `0`, so the joined view exposes the
successful attempt index for honest payments only (matching contract §12.1:
`Prove(x, w)` returns no attempt count). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.Join2

open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

local notation "Pw" => ManySpend.Capacity.providerReadCap

/-- Own-prover reply into `AttSampler.Wire = Publication × Nat` that strips the
successful attempt index (always emitting constant `0`), so `Prove(x, w)` reveals
no attempt count while remaining compatible with `attAdapter.verifyPub`. -/
def attOwnReplyNoCount (serialize : Serializer8) (x : AspisRR.Public) (pc : PC50)
    (r : CallResult21) : Reply attAdapter.Wire :=
  match PublicProvider.nativeReply serialize x pc r with
  | some pub => some (pub, 0)
  | none => none

theorem attOwnReplyNoCount_snd_eq_zero (serialize : Serializer8) (x : AspisRR.Public)
    (pc : PC50) (r : CallResult21) (pub : ManySpend2.AspisPublication.Publication) (att : Nat)
    (h : attOwnReplyNoCount serialize x pc r = some (pub, att)) : att = 0 := by
  unfold attOwnReplyNoCount at h
  cases hr : PublicProvider.nativeReply serialize x pc r with
  | none =>
    rw [hr] at h
    cases h
  | some p =>
    rw [hr] at h
    cases h
    rfl

/-- Statement-dispatched honest-prover environment over any `OutputAdapter W`.
`ownProve` uses `protoOf x` directly (never inspecting `rows` or a fallback row),
returns `.done none` on `protoOf x = none`, and formats replies via `ownReply`. -/
def statementEnv (W : OutputAdapter) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire) :
    HonestCall.Environment AspisRR.Public (ManySpend.Witness F) W.Wire Bytes State Unit
      (WireMulti.Seed rows) where
  verify := fun pub =>
    match W.verifyPub pub with
    | some p => (@ManySpend.Camp.environment (ManySpend.Witness F) (WireMulti.Seed rows) D).verify p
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

theorem statementEnv_refusal (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire)
    (ctx : Unit) (x : AspisRR.Public) (w : ManySpend.Witness F)
    (seed : WireMulti.Seed rows) (h : protoOf x = none) :
    (statementEnv W rows protoOf aw ae serialize ownWallet D ownReply).ownProve ctx x w seed =
      .done none := by
  simp only [statementEnv, h]

theorem statementEnv_verifyReads (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire)
    (pub : W.Wire) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H
      ((statementEnv W rows protoOf aw ae serialize ownWallet D ownReply).verify pub) ≤ 1111 := by
  cases h : W.verifyPub pub with
  | none =>
    simp only [statementEnv, h]
    exact Nat.zero_le _
  | some p =>
    simp only [statementEnv, h]
    exact @ManySpend.Camp.verifyReads (ManySpend.Witness F) (WireMulti.Seed rows) D p H

private theorem queries_bind_done {Q A R S : Type} (H : Q → A)
    (p : HonestCall.Program Q A R) (f : R → S) :
    ManySpend.FiniteTree.queries H (p.bind fun r => .done (f r)) =
      ManySpend.FiniteTree.queries H p := by
  induction p with
  | done r => rfl
  | ask q next ih =>
    simp only [HonestCall.Program.bind, ManySpend.FiniteTree.queries, ih]

theorem statementEnv_ownReads (W : OutputAdapter)
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ownReply : Serializer8 → AspisRR.Public → PC50 → CallResult21 → Reply W.Wire)
    (ctx : Unit) (pub : AspisRR.Public) (w : ManySpend.Witness F)
    (seed : WireMulti.Seed rows) (H : Bytes → State) :
    ManySpend.FiniteTree.queries H
      ((statementEnv W rows protoOf aw ae serialize ownWallet D ownReply).ownProve ctx pub w seed) ≤ Pw := by
  dsimp only [statementEnv]
  cases protoOf pub with
  | none =>
    simp only [ManySpend.FiniteTree.queries]
    exact Nat.zero_le _
  | some P =>
    rw [queries_bind_done, ManySpend.Camp.convert_queries]
    exact ManySpend.Capacity.native_read_envelope H _ _

/-- Evaluate an `HonestCall.Program` against an oracle `H`. -/
def evalProg {Q A R : Type} (H : Q → A) : HonestCall.Program Q A R → R
  | .done r => r
  | .ask q next => evalProg H (next (H q))

private theorem evalProg_bind_done {Q A R S : Type} (H : Q → A)
    (p : HonestCall.Program Q A R) (f : R → S) :
    evalProg H (p.bind fun r => .done (f r)) = f (evalProg H p) := by
  induction p with
  | done r => rfl
  | ask q next ih => exact ih (H q)

/-- With `attOwnReplyNoCount`, every published reply from `statementEnv.ownProve`
has second coordinate `0` (no attempt count exposed; only honest payments through
`WireMulti.provider attAdapter` carry the successful attempt index). -/
theorem statementEnv_att_ownProve_snd_eq_zero
    {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (rows : Fin m → Multi.Row pivot F E)
    (protoOf : AspisRR.Public → Option (PublicProtocol pivot F E))
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (serialize : Serializer8) (ownWallet : WalletStore)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (ctx : Unit) (x : AspisRR.Public) (w : ManySpend.Witness F)
    (seed : WireMulti.Seed rows) (H : Bytes → State)
    (pub : ManySpend2.AspisPublication.Publication) (att : Nat)
    (h : evalProg H
      ((statementEnv attAdapter rows protoOf aw ae serialize ownWallet D attOwnReplyNoCount).ownProve
        ctx x w seed) = some (pub, att)) :
    att = 0 := by
  dsimp only [statementEnv] at h
  cases hp : protoOf x with
  | none =>
    rw [hp] at h
    simp only [evalProg] at h
    cases h
  | some P =>
    rw [hp] at h
    dsimp only at h
    rw [evalProg_bind_done] at h
    exact attOwnReplyNoCount_snd_eq_zero serialize x seed.realCoins _ pub att h

end ManySpend.Join2
end
