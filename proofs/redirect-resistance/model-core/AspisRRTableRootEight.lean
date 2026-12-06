import AspisRRTableB4Call

/-! Table-provider eight root-data conjuncts (`tbl5`, Conjuncts 1–3 & 5–9 of
`ProviderRootDataCleanS`): imports ONLY `AspisRRTableB4Call` (no `AspisRRFixDRoot`,
no `AspisRRTableAbsLabels`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap
open AspisRR.SplitA AspisRR.Seam.Generic
open AspisRR.BlitzB2c AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3 AspisRR.BlitzB2cW4
open AspisRR.BlitzAll4 AspisRR.BlitzAll5
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4

section TableRootEight

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall tableCall

/-- Conjuncts 1–3 and 5–9 of `ProviderRootDataCleanS` for `tableCallS` at any target list
`tgtList` covering `fixedCallTargets` of every row's tape at `owner`. -/
theorem table_root_eight_of_tgt
    (Env : EnvT F TSeed) (C : CampT F)
    (d : DrawT TSeed) (H : Bytes → State) (owner : Nat) (addr : Bytes)
    (hshown : ShownByD (simJournal T Env () C { d with oracle := H }) owner)
    (hinst : InstalledBy (simJournal T Env () C { d with oracle := H }) owner addr)
    (hroot : AspisRR.RealReuseKS.RootShape addr)
    (tgtList : List State)
    (hTgt : ∀ rIdx : Fin m,
      let p := prm rIdx
      ∀ y ∈ fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint (rd.proj rIdx (d.simSamplerCoins owner)).publicTape,
        y ∈ tgtList) :
    let dH := { d with oracle := H }
    let rc := tableCallS prm T rd Env C dH H owner addr
    addr = node rc.left.root rc.right.root ∧
    Opening.ProviderReadsOwnPaths node rc.oracle rc.ownPaths (rc.auxiliary.map Prod.fst) ∧
    (∀ av ∈ rc.auxiliary, av.2 = rc.oracle av.1) ∧
    AspisRR.BlitzB2cW2.ProviderFrontierResidual rc.left rc.right rc.auxiliary tgtList ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.left ∧
    PartialTree.LeafRecorded SaltedLeaf rc.auxiliary rc.right ∧
    AspisRR.BlitzB2cW2.ProviderOpenedPositionsResidual rc.root rc.left rc.right rc.opened ∧
    rc.opened.card ≤ 22 := by
  dsimp only
  let dH := { d with oracle := H }
  let z := callPrefixRun T Env () C owner dH
  obtain ⟨h, j, pub, replay, t, _, _, _, hdraw, hrc, haddr, _⟩ :=
    table_shown_call_decomp prm T rd Env C d H owner addr hshown hinst hroot
  let x := T.base.publicOf d.family h.c h.r
  let row := rd.lookup x
  let pRow := prm row
  let rseed := rd.proj row (d.simSamplerCoins owner)
  let rrc := ManySpend.Rpl.Root.rplRootCall pivot pRow.g pRow.base pRow.words pRow.layout pRow.tower
    pRow.ext pRow.terminal pRow.queryPoint pRow.foldPoint rseed.publicTape j pub H z.final t
  have eight := ManySpend.Rpl.Root.rpl_provider_root_data_eight pivot pRow.g pRow.base pRow.words
    pRow.layout pRow.tower pRow.ext pRow.terminal pRow.queryPoint pRow.foldPoint
    pRow.earlyGuard pRow.traceGuard pRow.guard4
    (adapterView pRow.variant pRow.available x h.ss) rseed.simCoins
    (effective z.final.patches H x.pubBytes)
    rseed.publicTape j pub replay hdraw H z.final t tgtList (hTgt row)
  have hrcS : tableCallS prm T rd Env C dH H owner addr = toSoundnessCallT rrc :=
    congrArg toSoundnessCallT hrc
  rw [hrcS]
  exact ⟨Eq.trans haddr eight.1, eight.2.1, eight.2.2.1, eight.2.2.2.1, eight.2.2.2.2.1,
    eight.2.2.2.2.2.1, eight.2.2.2.2.2.2.1, eight.2.2.2.2.2.2.2⟩

end TableRootEight

#check @table_root_eight_of_tgt
#print axioms table_root_eight_of_tgt

end AspisRR.TableRoot
