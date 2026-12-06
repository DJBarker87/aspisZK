import MultiSchedule
import AllPayA

/-! Finite tables of successful compiler returns. Payment-side predicates are
supplied per member; no adaptive campaign bound is asserted by this assembly. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace ManySpend.Multi
open PTOP.R2L PTOP.Satisfier
open ManySpend.OnePayment V1Close
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate55fP
open PTOP.AspisPrivacyCertificate62
open AspisV8R19.SourceDuplexStep
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

structure CompiledPayment where
  effects : Compile.SourceEffects
  payment : I3.Payment32
  compiled : I1.Compilation

def compiledRow (c : CompiledPayment) : Row Compile.maskPivot F E where
  protocol := AllPay.protocol c.effects c.payment c.compiled
  aw := c.effects.allocateWeights
  ae := c.effects.allocateEvaluation
  witness := AllPay.witness c.effects c.payment c.compiled
  publicInput := (Compile.compiledSourceModel c.effects c.payment c.compiled).publicInput
  wallet := AllPay.wallet c.effects
  ready := AllPay.ready c.effects

/-- Literal application of AllPay A, with just a common wallet-law transport. -/
theorem compiledRow_side (c : CompiledPayment)
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : I3.CompileReturn32 c.payment c.compiled)
    (weights_total : ∀ material key, c.effects.allocateWeights material key = true)
    (evaluation_total : ∀ query, c.effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : c.effects.mu = mu) (hnu : c.effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsChk : ℚ) (hEps : 0 ≤ epsChk) :
    let row := compiledRow c
    PaymentSide row.protocol row.aw row.ae row.witness row.publicInput row.wallet row.ready mu nu epsChk := by
  subst mu
  subst nu
  exact AllPay.payment_side c.effects c.payment c.compiled platform range reserve mapRow optionEq andT andW trailing
    returned weights_total evaluation_total walletKeys epsChk hEps

/-- A list is indexed by Fin length; the fallback forces an actual nonempty
member. The campaign may choose any allowed note in any order and repeat it. -/
def compiledRows (schedule : List CompiledPayment) (i : Fin schedule.length) : Row Compile.maskPivot F E :=
  compiledRow schedule[i]

theorem finite_compiled_schedule_side (schedule : List CompiledPayment)
    (fallback : Fin schedule.length) (entry : Nat → Fin schedule.length)
    (distinct : Function.Injective (fun i => (compiledRows schedule i).publicInput))
    (platform : I1.PlatformWord64) (range : I2.StdRangeInclusiveContains)
    (reserve : I2.StdVecReserveContents) (mapRow : I2.StdArrayMapIdentityM31)
    (optionEq : I1.StdOptionEqU32)
    (andT : I1.StdFeeAndThenTransfer22) (andW : I1.StdFeeAndThenWithdrawal22)
    (trailing : I3.StdU16TrailingZerosAdopted16Nov)
    (returned : ∀ i : Fin schedule.length, I3.CompileReturn32 schedule[i].payment schedule[i].compiled)
    (weights_total : ∀ (i : Fin schedule.length) material key,
      schedule[i].effects.allocateWeights material key = true)
    (evaluation_total : ∀ (i : Fin schedule.length) query, schedule[i].effects.allocateEvaluation query = true)
    (mu : PC50 → ℚ) (nu : CoinCoord50 → State → ℚ)
    (hmu : ∀ i : Fin schedule.length, schedule[i].effects.mu = mu)
    (hnu : ∀ i : Fin schedule.length, schedule[i].effects.nu = nu)
    (walletKeys : KeysProduct55 (_root_.Equiv.refl PC50) nonceKey63 mu 190 nu)
    (epsChk : ℚ) (hEps : 0 ≤ epsChk) :
    ScheduleSide (compiledRows schedule) fallback entry mu nu epsChk := by
  apply schedule_side (compiledRows schedule) fallback entry distinct mu nu epsChk
  intro i
  exact compiledRow_side schedule[i] platform range reserve mapRow optionEq andT andW trailing
    (returned i) (weights_total i) (evaluation_total i) mu nu (hmu i) (hnu i) walletKeys epsChk hEps

end ManySpend.Multi
end
#print axioms ManySpend.Multi.compiledRow_side
#print axioms ManySpend.Multi.finite_compiled_schedule_side
