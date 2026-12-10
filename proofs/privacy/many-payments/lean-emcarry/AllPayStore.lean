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
    (platform : I1.PlatformWord64)
    (reserve : I2.StdVecTryReserveExactContents)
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
      platform reserve trailing returned
  let m := Compile.compiledSourceModel
    { effects with store := st.nonces, history := st.history } payment compiled
  exact AllPayModel.original_of_model m hi hg hw hp hgeo hc hd hv hn hh hmd hmc hps hpt
    weights_total evaluation_total

/-- Unconditional witness validity under the muted copy residual and total LogUp helper
(no `helperClear23` guard, no `reserve` assumption). -/
theorem witnessTotal_at_store
    (platform : I1.PlatformWord64)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 payment compiled) :
    PTOP.ComposeCheckZero.witnessValidTotal_added (M).pivot
      (protocol effects payment compiled).g
      (protocol effects payment compiled).base
      (protocolLayout (protocol effects payment compiled))
      (protocol effects payment compiled).words
      (protocol effects payment compiled).tower
      (witness effects payment compiled).pre
      (witness effects payment compiled).index
      (witness effects payment compiled).variant
      (protocol effects payment compiled).terminal := by
  obtain ⟨hn, hhb, hmd, hmc, hps, hpt⟩ :=
    all_compiled_payment_total_facts effects payment compiled platform trailing returned
  exact AllPayModel.witnessTotal_of_model (M) hn hhb hmd hmc hps hpt

end ManySpend.OnePayment.AllPay
end
#print axioms ManySpend.OnePayment.AllPay.original_at_store
#print axioms ManySpend.OnePayment.AllPay.witnessTotal_at_store
