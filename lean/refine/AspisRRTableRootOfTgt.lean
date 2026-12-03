import AspisRRTableRootRaw
import AspisRRTableRootEight
import AspisRRFixDRoot

/-! Table-provider `ProviderRootDataCleanS` for any target list `tgt` covering
`fixedCallTargets` (`tbl5`): imports `AspisRRTableRootRaw`, `AspisRRTableRootEight`,
and `AspisRRFixDRoot` (NO `AspisRRTableAbsLabels`), assembling all 9 conjuncts in
pure term mode. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealKSBridge AspisRR.SplitA
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4

section TableRootOfTgt

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall
  tableCall tableCallS

/-- `ProviderRootDataCleanS` for any abstract table provider `T` with `RowDispatch prm T`,
`call := tableCallS`, and any target list `tgt` covering every row's `fixedCallTargets`. -/
theorem table_providerRootDataCleanS_of_tgt
    (Env : EnvT F TSeed)
    (D : Decoder) (toIn : RplWire → AspisR1.OraclePortStoredExperimentC4.Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (law : HonestCall.Law (DrawT TSeed))
    (C : CampT F) (pad : AspisR1.OraclePortStoredExperimentC4.Input) (kSub : Nat)
    (tgt : DrawT TSeed → List State)
    (hTgt : ∀ d ∈ law.weights.map Prod.fst, ∀ (H : Bytes → State) (owner : Nat),
      ShownByD (simJournal T Env () C { d with oracle := H }) owner →
      ∀ rIdx : Fin m,
        let p := prm rIdx
        ∀ y ∈ fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
          p.queryPoint p.foldPoint (rd.proj rIdx (d.simSamplerCoins owner)).publicTape,
          y ∈ tgt d) :
    AspisRR.FixD.ProviderRootDataCleanS T Env () D toIn law C pad kSub tgt
      (tableCallS prm T rd Env C) :=
  fun d hd H owner addr hshown hinst hroot =>
    let eight := table_root_eight_of_tgt prm T rd Env C d H owner addr hshown hinst hroot (tgt d)
      (hTgt d hd H owner hshown)
    ⟨eight.1, eight.2.1, eight.2.2.1,
      fun hsub hno p hp a ha =>
        table_hRawLog_guarded prm T rd Env D toIn hver C pad kSub d H owner addr
          hshown hinst hroot hsub p hp a ha (hno p hp a ha),
      eight.2.2.2.1, eight.2.2.2.2.1, eight.2.2.2.2.2.1, eight.2.2.2.2.2.2.1, eight.2.2.2.2.2.2.2⟩

end TableRootOfTgt

#check @table_providerRootDataCleanS_of_tgt
#print axioms table_providerRootDataCleanS_of_tgt

end AspisRR.TableRoot
