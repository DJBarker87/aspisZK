import AspisRRTableRootOfTgt
import AspisRRTableRootTgt

/-! Table-provider `ProviderRootDataCleanS` (`tbl5`, Fact A):
for any abstract table provider `T` equipped with `RowDispatch prm T`,
`ProviderRootDataCleanS T Env () D toIn law C pad kSub (coinTargets n (absLabels prm T rd) []) (tableCallS prm T rd Env C)`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealKSBridge AspisRR.RealSwap
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4

section TableRoot

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall
  tableCall tableCallS absLabels AspisRR.FixB.coinTargets

/-- Fact (A): `ProviderRootDataCleanS` for any abstract table provider `T` with `RowDispatch prm T`,
`call := tableCallS`, and `tgt := coinTargets n (absLabels prm T rd) []`, under `hver` and
`CallsBelow n C`. -/
theorem table_providerRootDataCleanS
    (Env : EnvT F TSeed)
    (D : Decoder) (toIn : RplWire → AspisR1.OraclePortStoredExperimentC4.Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (law : HonestCall.Law (DrawT TSeed))
    (C : CampT F) (pad : AspisR1.OraclePortStoredExperimentC4.Input) (kSub n : Nat)
    (hCalls : CallsBelow n C) :
    AspisRR.FixD.ProviderRootDataCleanS T Env () D toIn law C pad kSub
      (AspisRR.FixB.coinTargets n (absLabels prm T rd) [])
      (tableCallS prm T rd Env C) :=
  table_providerRootDataCleanS_of_tgt prm T rd Env D toIn hver law C pad kSub
    (AspisRR.FixB.coinTargets n (absLabels prm T rd) [])
    (fun d _ H owner hshown rIdx =>
      fixedCallTargets_mem_coinTargets_absLabels prm T rd Env C n [] hCalls d H owner hshown rIdx)

end TableRoot

#check @table_providerRootDataCleanS
#print axioms table_providerRootDataCleanS

end AspisRR.TableRoot
