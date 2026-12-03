import AspisRRTableCoreSys
import AspisRRTablePrefixDefs

/-! Table-provider slot system (`tbl8`, Part 2):
`tableSlotSys` instantiates `coreSlotSys` with `tablePubInfo`, `tablePriorReadsOf`,
and `tableEarlierPatchesOf`, plus the named per-row opening-length premise `RowOpenLen22`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableGlue

open HonestCall HonestCall.Rev2
open V1Close
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix

attribute [local irreducible] callDraw execute treeTasks

section TableSys
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)

/-- Per-row opening-length premise (`pub.openings.length ≤ 22`), discharged at each row
by `ManySpend.MultiRpl.Openings.row_hOpenLen`. -/
def RowOpenLen22 (p : RowParams pivot F E) : Prop :=
  ∀ v pc dig tape j pub replay,
    rowCallDraw p v pc dig tape = .inr (some (j, pub, replay)) →
    pub.openings.length ≤ 22

variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- Raw-oracle `CallSlotSystem D` for an abstract table provider `T` with `RowDispatch prm T`
and `TableDraw D calls TSeed`. Fits `earlier_below_root_patch_boundD_guarded_lawInd` directly. -/
def tableSlotSys
    (Env : EnvP F TSeed) (C : CampP F) (D : Finset Bytes) (calls : Nat)
    (defaultState : State) (td : TableDraw D calls TSeed)
    (owner : Fin calls) (real sim : Fin calls → TSeed) : CallSlotSystem D :=
  coreSlotSys D defaultState
    (fun table => tablePubInfo prm T rd Env C td owner table real sim)
    (fun table => tablePriorReadsOf T Env C td owner table real sim)
    (fun table => tableEarlierPatchesOf T Env C td owner table real sim)

end TableSys
end AspisRR.TableGlue

#check @AspisRR.TableGlue.RowOpenLen22
#check @AspisRR.TableGlue.tableSlotSys
