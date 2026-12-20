import RrFixPublicFactor
import MultiRpl
import AspisRRRealWitnessGame
import F2Reduction

/-! Public-statement answers for the compiled F2 witness game. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace AspisE2E.F2Fac
open PTOP PTOP.R2L PTOP.Satisfier PTOP.AspisPrivacyCertificate50P
open ManySpend ManySpend.Multi ManySpend.RrFix
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PVSim.Causal HonestCall HonestCall.Rev2 AspisRR.RealWitnessGame
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

abbrev Query := Unit × ManySpend.Request
abbrev Table := Nat → AspisRR.Public

def answer (t : Table) (q : Query) : Option AspisRR.Public :=
  if q.2.publicInput = t q.2.note then some q.2.publicInput else none

theorem answer_injective : Function.Injective answer := by
  intro s t h
  funext n
  have hx := congrFun h ((), ⟨n, s n⟩)
  by_contra hne
  simp [answer, hne] at hx

variable (sched : List CompiledPayment) (hne : 0 < sched.length)
def serial (c : CompiledPayment) : AspisRR.Public :=
  Compile.sourcePublic (I3.publicOf32 c.payment c.compiled)

def routed (n : Nat) : AspisRR.Public :=
  serial sched[fixedEntry sched.length hne n]

variable {mu : PC50 → ℚ} {nu : CoinCoord50 → State → ℚ} {eps : ℚ}
variable (side : ScheduleSide (compiledRows sched) (fixedFallback _ hne) (fixedEntry _ hne) mu nu eps)
  (initial simInitial : WalletStore) (cost : ManySpend.Request → CallCost)
  (charges : ManySpend.Request → CallCharges) (serialize : Serializer8)
  (exposed : ManySpend2.AspisPublication.Publication → List Bytes)

def actual (q : Query) : Option AspisRR.Public :=
  pubOracle (MultiRpl.provider (compiledRows sched) (fixedFallback _ hne) (fixedEntry _ hne)
    side initial simInitial cost charges serialize exposed).base () q.1 q.2

theorem actual_eq :
    actual sched hne side initial simInitial cost charges serialize exposed =
      answer (routed sched hne) := by
  funext q
  change (if @decide (sourcePublicCheck q.2.publicInput = true ∧
      q.2.publicInput = routed sched hne q.2.note) (Classical.propDecidable _) then
      some q.2.publicInput else none) = _
  have hg : sourcePublicCheck (routed sched hne q.2.note) = true := Compile.source_public_guard _
  by_cases he : q.2.publicInput = routed sched hne q.2.note
  · simp [answer, he, hg]
  · simp [answer, he]

#print axioms actual_eq
end AspisE2E.F2Fac
