import AllPayData
import R2LAllPayments

/-! The seven payment premises for every successful compiled payment.
The compiler is used again at each wallet state; no pinned witness, availability
or allocation convention is substituted for the supplied effects. -/
#eval IO.eprintln "AllPayStore: imports loaded"
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace ManySpend.OnePayment.AllPay
open PTOP.R2L PTOP.Satisfier
open V1Close ManySpend.AdaptivePublic
open PTOP.AspisPrivacyCertificate62.AdaptiveAspis
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

variable (effects : Compile.SourceEffects) (payment : I3.Payment32) (compiled : I1.Compilation)
local notation "M" => Compile.compiledSourceModel effects payment compiled

/-- Rebinding wallet state preserves the compiler-dependent record and all
seventeen facts; the R2L theorem quantifies over these effects. -/
theorem original_at_store
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 payment compiled)
    (weights_total : ∀ material key, effects.allocateWeights material key = true)
    (evaluation_total : ∀ query, effects.allocateEvaluation query = true)
    (st : WalletStore) :
    OriginalHypotheses (candidateData (protocol effects payment compiled)
      effects.allocateWeights effects.allocateEvaluation (witness effects payment compiled)
      (M).publicInput st) := by
  obtain ⟨_, _, _, _, hi, hg, hw, hp, hgeo, hc, hd, hv, hn, hh, hmd, hmc, hps, hpt⟩ :=
    all_compiled_payment_hypotheses
      { effects with store := st.nonces, history := st.history } payment compiled
      platform range reserve mapRow optionEq andT andW trailing returned
  let m := Compile.compiledSourceModel
    { effects with store := st.nonces, history := st.history } payment compiled
  exact AllPayModel.original_of_model m hi hg hw hp hgeo hc hd hv hn hh hmd hmc hps hpt
    weights_total evaluation_total

end ManySpend.OnePayment.AllPay
end
#print axioms ManySpend.OnePayment.AllPay.original_at_store
