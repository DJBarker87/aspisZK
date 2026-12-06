import MsFinalAvail
import Join2Env

/-! Sanity check for own proofs outside `U`: a valid semantic statement
`xOut = Compile.sourcePublic pubOut` OUTSIDE `U` passes `RP.base.relation`,
reaches `env.ownProve` in `pscheduled`, and any published own-proof reply has
second coordinate `0` (no attempt count exposed). -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096

noncomputable section
open Classical

namespace ManySpend.MsFinal.Sanity

open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment ManySpend.Multi ManySpend.WireMulti ManySpend.Join2 ManySpend.Own3
open AnyPayList V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open PVSim.Causal PVSim.Prelude
open HonestCall HonestCall.Rev2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open ManySpend.AdaptivePublic ManySpend.PublicProvider

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

local notation "Wire" => ManySpend.AttSampler.Wire

theorem sanity_outside_U_ownProve_reaches_prover
    (U : List CompiledPayment) (c0 : CompiledPayment) (h0 : c0 ∈ U)
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ c ∈ U, I3.CompileReturn32 c.payment c.compiled)
    (weights_total : ∀ c ∈ U, ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ c ∈ U, ∀ query, c.effects.allocateEvaluation query = true)
    (A : Nat → Fin 16 → Bool)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ c ∈ U, c.effects.mu = mu)
    (hnu : ∀ c ∈ U, c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (st0 ownWallet : WalletStore)
    (ownEffects : Compile.SourceEffects)
    (cost : ManySpend.Request → HonestCall.CallCost)
    (charges : ManySpend.Request → HonestCall.CallCharges)
    (serialize : PVSim.Causal.Serializer8)
    (exposed : Wire → List Bytes)
    (D : AspisR1.LiteralByteProtocol.Decoder)
    (pubOut : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (wOut : ManySpend.Witness F)
    (hmiss : ∀ c ∈ U, anyPub c ≠ Compile.sourcePublic pubOut)
    (hvalid :
      let P_own := ManySpend.Own2.protocolOfPublic ownEffects pubOut
      ManySpend.Relation Compile.maskPivot P_own.g P_own.base (protocolLayout P_own)
        P_own.words P_own.tower P_own.terminal (Compile.sourcePublic pubOut) wOut)
    (mode : Nat → World)
    (d : Draw Unit Bytes State (WireMulti.Seed (compiledRows (anyTable U))))
    (next : Reply Wire → HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit)
    (c : Unit) (st ss : WalletStore) (i j o : Nat) :
    let xOut := Compile.sourcePublic pubOut
    let schedule := anyTable U
    let fallback := anyFallback U c0 h0
    let entry := anyEntry U c0 h0
    let rows := compiledRows schedule
    let distinct := anyTable_distinct U
    let side := finite_compiled_schedule_side schedule fallback entry distinct platform range reserve
      mapRow optionEq andT andW trailing (fun k => returned _ (anyTable_mem U k))
      (fun k => weights_total _ (anyTable_mem U k)) (fun k => evaluation_total _ (anyTable_mem U k))
      mu nu (fun k => hmu _ (anyTable_mem U k)) (fun k => hnu _ (anyTable_mem U k)) walletKeys 0 (le_refl 0)
    let rel := relSpecOfProto rows fallback entry side distinct (ManySpend.Own2.ownProtoOf ownEffects)
      (ownProtoOf_compiled_tableAgree schedule ownEffects)
    let RP := providerWithA attAdapter rows fallback entry side rel st0 blankStore A cost charges serialize exposed
    let env := statementEnv attAdapter rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D attOwnReplyNoCount
    (∀ idx : Fin schedule.length, (rows idx).publicInput ≠ xOut) ∧
    RP.base.relation xOut wOut ∧
    (pscheduled RP env mode d (.prove xOut wOut next) c st ss i j o =
      (embed (external RP.base (.ownProver o) (env.ownProve c xOut wOut (d.ownCoins o)) st ss)).bind (fun z =>
        .mark (.ownReply xOut z.1) (pscheduled RP env mode d (next z.1) c z.2.1 z.2.2 i j (o + 1)))) ∧
    (∀ (H : Bytes → State) (pub : ManySpend2.AspisPublication.Publication) (att : Nat),
      evalProg H (env.ownProve c xOut wOut (d.ownCoins o)) = some (pub, att) → att = 0) := by
  intro xOut schedule fallback entry rows distinct side rel RP env
  have hnot : ∀ idx : Fin schedule.length, (rows idx).publicInput ≠ xOut := fun idx =>
    hmiss _ (anyTable_mem U idx)
  have hproto : ManySpend.Own2.ownProtoOf ownEffects xOut =
      some (ManySpend.Own2.protocolOfPublic ownEffects pubOut) :=
    Own3.ownProtoOf_sourcePublic ownEffects pubOut
  have hrel : RP.base.relation xOut wOut := by
    change Own3.ownRelation (ManySpend.Own2.ownProtoOf ownEffects) xOut wOut
    unfold Own3.ownRelation
    rw [hproto]
    exact hvalid
  refine ⟨hnot, hrel, ?_, ?_⟩
  · simp only [pscheduled]
    have hdec : @decide (RP.base.relation xOut wOut) (RP.base.relationDecidable xOut wOut) = true :=
      decide_eq_true hrel
    rw [hdec]; rfl
  · intro H pub att h
    exact statementEnv_att_ownProve_snd_eq_zero rows (ManySpend.Own2.ownProtoOf ownEffects)
      ownEffects.allocateWeights ownEffects.allocateEvaluation serialize ownWallet D
      c xOut wOut (d.ownCoins o) H pub att h

end ManySpend.MsFinal.Sanity
end
