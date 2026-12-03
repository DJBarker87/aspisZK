import AspisRRTableGlueCarrier
import AspisRRTableGlueAdaptive
import AspisRRTableGlueLeaf
import AspisRRTableGlueHit
import AspisRRTablePrefixLen

/-! Table-provider B4 slot-facts bundle (`tbl8`, Part 7):
packages all hypotheses of `ManySpend.MultiRpl.B4.Guarded.earlier_below_root_patch_boundD_guarded_lawInd`
(`MultiRplB4Guarded.lean:584`) at `call := tableCall prm T rd Env C` into one structure
`TableSlotFacts` and one `Prop`-level conjunction theorem `table_slot_facts_conj_120` (with `Pcap = 120`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableGlue

open HonestCall HonestCall.Rev2
open V1Close
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealDelivered AspisRR.RealReuseKS AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealHidden AspisRR.RealSwap AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Root ManySpend.Rpl.Root3
open AspisRR.Table AspisRR.TableB4 AspisRR.TableCore AspisRR.TablePrefix

attribute [local irreducible] callDraw execute treeTasks tableCall

section TableBundle
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- All slot-system data and hypotheses required by
`ManySpend.MultiRpl.B4.Guarded.earlier_below_root_patch_boundD_guarded_lawInd`
at `call := tableCall prm T rd Env C`. -/
structure TableSlotFacts
    (Env : EnvP F TSeed) (C : CampP F) (D : Finset Bytes) (calls Nr Pcap : Nat)
    (defaultState : State) (td : TableDraw D calls TSeed) where
  hCallsBelow : ∀ d owner, ShownByD (simJournal T Env () C d) owner → owner < calls
  slotSys : Fin calls → (Fin calls → TSeed) → (Fin calls → TSeed) → CallSlotSystem D
  hAdaptive : ∀ owner real sim, AdaptiveSound Nr calls Pcap defaultState (slotSys owner real sim)
  rowOf : Fin calls → (↥D → State) → (Fin calls → TSeed) → (Fin calls → TSeed) → Fin m
  viewOf : Fin calls → (↥D → State) → (Fin calls → TSeed) → (Fin calls → TSeed) → PublicView
  digOf : Fin calls → (↥D → State) → (Fin calls → TSeed) → (Fin calls → TSeed) → State
  priorReadsOf : Fin calls → (↥D → State) → (Fin calls → TSeed) → (Fin calls → TSeed) → List Bytes
  earlierPatchesOf : Fin calls → (↥D → State) → (Fin calls → TSeed) → (Fin calls → TSeed) → List Bytes
  hPriorLen : ∀ owner table real simRest, (priorReadsOf owner table real simRest).length ≤ Nr
  hPatchLen : ∀ owner table real simRest,
    (earlierPatchesOf owner table real simRest).length ≤ calls * Pcap
  hOwnerCausal : ∀ owner table real simRest seed,
    let row := rowOf owner table real simRest
    let Pj := prm row
    let rseed := rd.proj row seed
    (slotSys owner real (replaceSeed simRest owner seed)).priorReads table =
      priorReadsOf owner table real simRest ∧
    (slotSys owner real (replaceSeed simRest owner seed)).earlierPatches table =
      earlierPatchesOf owner table real simRest ∧
    (LevelPriorHit (slotSys owner real (replaceSeed simRest owner seed)) table 0 →
      ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words Pj.layout Pj.tower Pj.ext
        Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
        (viewOf owner table real simRest) rseed.simCoins (digOf owner table real simRest)
        id rseed.publicTape),
        z.1 ∈ priorReadsOf owner table real simRest ++ earlierPatchesOf owner table real simRest)
  leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
    PublicTR (decodePublic40 (publicTCReader tc)).queries
  hLeafSelfColl : ∀ owner table real simRest seed,
    let row := rowOf owner table real simRest
    let tape := (rd.proj row seed).publicTape
    LevelSelfColl (slotSys owner real (replaceSeed simRest owner seed)) table 0 →
    ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
      leafCoord (tape k).tc p₁ ≠ leafCoord (tape k).tc p₂ ∧
      (tape k).tr (leafCoord (tape k).tc p₁) = (tape k).tr (leafCoord (tape k).tc p₂)
  hHitCover : ∀ (owner : Fin calls) table real sim,
    let d := td.draw table real sim
    (LeafHitAtD HonestCall.Draw.oracle
        (fun d' k => ShownByD (simJournal T Env () C d') k)
        (fun d' k a => InstalledBy (simJournal T Env () C d') k a)
        AspisRR.RealReuseKS.RootShape
        (fun d' k => patchesBeforeCall (simJournal T Env () C d') k)
        (tableCall prm T rd Env C) owner.val d →
      LevelPriorHit (slotSys owner real sim) table 0) ∧
    (¬ SlotStale (slotSys owner real sim) table →
      NodeHitAtD HonestCall.Draw.oracle
        (fun d' k => ShownByD (simJournal T Env () C d') k)
        (fun d' k a => InstalledBy (simJournal T Env () C d') k a)
        AspisRR.RealReuseKS.RootShape
        (fun d' k => patchesBeforeCall (simJournal T Env () C d') k)
        (tableCall prm T rd Env C) owner.val d →
      ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
        (slotSys owner real sim).nodeAddrAt defaultState table p h ∈
          (slotSys owner real sim).earlierPatches table)

/-- Construct `TableSlotFacts` for any patch cap `Pcap` and carrier `D ⊇ tableFullCarrier prm extra`. -/
def table_slot_facts
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hCardState : Fintype.card State = 2 ^ 256)
    (Env : EnvP F TSeed) (C : CampP F) (extra D : Finset Bytes)
    (calls Nr Pcap : Nat) (defaultState : State) (td : TableDraw D calls TSeed)
    (defaultRow : Fin m) (defaultView : PublicView)
    (b : HonestCall.Budget) (S I : Nat)
    (hdom : tableFullCarrier prm extra ⊆ D)
    (hCardLt : Nr + calls * Pcap < 2 ^ 512)
    (hNr : b.work + S + I + b.submissions * 1111 ≤ Nr)
    (hCalls : CallsBelow calls C)
    (hBudget : ∀ table real sim,
      Budgeted b (entries (simJournal T Env () C (td.draw table real sim))))
    (hReads : ∀ table real sim,
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) simSide ≤ S ∧
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) verOrigin ≤ I)
    (hcap : AspisRR.FixC.Swap.ProviderPatchCapBelow T calls Pcap)
    (hOpenLen : ∀ row : Fin m, RowOpenLen22 (prm row))
    (hMatch : ∀ row : Fin m, RowCallDrawOpeningsMatch (prm row))
    (hExecTree : TableExecuteReceiptsMatchTreeValOn)
    (hLeafCarrier : ∀ row : Fin m, RowLeafAddrsInAttemptCarrier (prm row)) :
    TableSlotFacts prm T rd Env C D calls Nr Pcap defaultState td :=
  let hPriorLen : ∀ owner table real sim,
      (tablePriorReadsOf T Env C td owner table real sim).length ≤ Nr :=
    fun owner table real sim =>
      Nat.le_trans (table_hPriorLen prm T rd Env C b S I td hBudget hReads owner table real sim) hNr
  let hPatchLen : ∀ owner table real sim,
      (tableEarlierPatchesOf T Env C td owner table real sim).length ≤ calls * Pcap :=
    table_hPatchLen T Env C Pcap td hcap
  let hD_card : Nr + calls * Pcap < D.card :=
    hD_card_of_tableFullCarrier prm hBytesInj hCardState extra D hdom Nr calls Pcap hCardLt
  let hD_nodes : ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ D :=
    hD_nodes_of_tableFullCarrier prm extra D hdom
  let hD_leaves := hD_leaves_of_tableFullCarrier prm extra D hdom hLeafCarrier
  { hCallsBelow := table_hCallsBelow T Env C calls hCalls
    slotSys := tableSlotSys prm T rd Env C D calls defaultState td
    hAdaptive := table_hAdaptive prm T rd Env C D calls Nr Pcap defaultState td
      hPriorLen hPatchLen hD_card hD_nodes hD_leaves hOpenLen
    rowOf := tableRowOf prm T rd Env C td defaultRow
    viewOf := tableViewOf prm T rd Env C td defaultView
    digOf := tableDigOf T Env C td
    priorReadsOf := tablePriorReadsOf T Env C td
    earlierPatchesOf := tableEarlierPatchesOf T Env C td
    hPriorLen := hPriorLen
    hPatchLen := hPatchLen
    hOwnerCausal := table_hOwnerCausal prm T rd Env C D calls Nr Pcap defaultState td
      defaultRow defaultView hPriorLen hPatchLen hD_card
    leafCoord := rplLeafCoordT
    hLeafSelfColl := table_hLeafSelfColl prm T rd hBytesInj hMatch Env C D calls
      defaultState td defaultRow defaultView
    hHitCover := table_hHitCover prm T rd Env C D calls defaultState td
      hD_nodes hD_leaves hOpenLen hExecTree }

/-- Specialization of `table_slot_facts` at `Pcap = 120` (`≤ calls * 120`). -/
def table_slot_facts_120
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hCardState : Fintype.card State = 2 ^ 256)
    (Env : EnvP F TSeed) (C : CampP F) (extra D : Finset Bytes)
    (calls Nr : Nat) (defaultState : State) (td : TableDraw D calls TSeed)
    (defaultRow : Fin m) (defaultView : PublicView)
    (b : HonestCall.Budget) (S I : Nat)
    (hdom : tableFullCarrier prm extra ⊆ D)
    (hCardLt : Nr + calls * 120 < 2 ^ 512)
    (hNr : b.work + S + I + b.submissions * 1111 ≤ Nr)
    (hCalls : CallsBelow calls C)
    (hBudget : ∀ table real sim,
      Budgeted b (entries (simJournal T Env () C (td.draw table real sim))))
    (hReads : ∀ table real sim,
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) simSide ≤ S ∧
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) verOrigin ≤ I)
    (hcap : AspisRR.FixC.Swap.ProviderPatchCapBelow T calls 120)
    (hOpenLen : ∀ row : Fin m, RowOpenLen22 (prm row))
    (hMatch : ∀ row : Fin m, RowCallDrawOpeningsMatch (prm row))
    (hExecTree : TableExecuteReceiptsMatchTreeValOn)
    (hLeafCarrier : ∀ row : Fin m, RowLeafAddrsInAttemptCarrier (prm row)) :
    TableSlotFacts prm T rd Env C D calls Nr 120 defaultState td :=
  table_slot_facts prm T rd hBytesInj hCardState Env C extra D calls Nr 120 defaultState td
    defaultRow defaultView b S I hdom hCardLt hNr hCalls hBudget hReads hcap
    hOpenLen hMatch hExecTree hLeafCarrier

/-- `Prop`-level conjunction of all 7 B4 hypotheses at `Pcap = 120`, `tableSlotSys`,
`tableRowOf`, `tableViewOf`, `tableDigOf`, `tablePriorReadsOf`, `tableEarlierPatchesOf`,
`rplLeafCoordT`, and `tableCall`. -/
theorem table_slot_facts_conj_120
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hCardState : Fintype.card State = 2 ^ 256)
    (Env : EnvP F TSeed) (C : CampP F) (extra D : Finset Bytes)
    (calls Nr : Nat) (defaultState : State) (td : TableDraw D calls TSeed)
    (defaultRow : Fin m) (defaultView : PublicView)
    (b : HonestCall.Budget) (S I : Nat)
    (hdom : tableFullCarrier prm extra ⊆ D)
    (hCardLt : Nr + calls * 120 < 2 ^ 512)
    (hNr : b.work + S + I + b.submissions * 1111 ≤ Nr)
    (hCalls : CallsBelow calls C)
    (hBudget : ∀ table real sim,
      Budgeted b (entries (simJournal T Env () C (td.draw table real sim))))
    (hReads : ∀ table real sim,
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) simSide ≤ S ∧
      readsFrom (entries (simJournal T Env () C (td.draw table real sim))) verOrigin ≤ I)
    (hcap : AspisRR.FixC.Swap.ProviderPatchCapBelow T calls 120)
    (hOpenLen : ∀ row : Fin m, RowOpenLen22 (prm row))
    (hMatch : ∀ row : Fin m, RowCallDrawOpeningsMatch (prm row))
    (hExecTree : TableExecuteReceiptsMatchTreeValOn)
    (hLeafCarrier : ∀ row : Fin m, RowLeafAddrsInAttemptCarrier (prm row)) :
    let F120 := table_slot_facts_120 prm T rd hBytesInj hCardState Env C extra D calls Nr
      defaultState td defaultRow defaultView b S I hdom hCardLt hNr hCalls hBudget hReads hcap
      hOpenLen hMatch hExecTree hLeafCarrier
    (∀ d owner, ShownByD (simJournal T Env () C d) owner → owner < calls) ∧
    (∀ owner real sim,
      AdaptiveSound Nr calls 120 defaultState (F120.slotSys owner real sim)) ∧
    (∀ owner table real simRest,
      (F120.priorReadsOf owner table real simRest).length ≤ Nr) ∧
    (∀ owner table real simRest,
      (F120.earlierPatchesOf owner table real simRest).length ≤ calls * 120) ∧
    (∀ owner table real simRest seed,
      let row := F120.rowOf owner table real simRest
      let Pj := prm row
      let rseed := rd.proj row seed
      (F120.slotSys owner real (replaceSeed simRest owner seed)).priorReads table =
        F120.priorReadsOf owner table real simRest ∧
      (F120.slotSys owner real (replaceSeed simRest owner seed)).earlierPatches table =
        F120.earlierPatchesOf owner table real simRest ∧
      (LevelPriorHit (F120.slotSys owner real (replaceSeed simRest owner seed)) table 0 →
        ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words Pj.layout Pj.tower Pj.ext
          Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
          (F120.viewOf owner table real simRest) rseed.simCoins
          (F120.digOf owner table real simRest) id rseed.publicTape),
          z.1 ∈ F120.priorReadsOf owner table real simRest ++
            F120.earlierPatchesOf owner table real simRest)) ∧
    (∀ owner table real simRest seed,
      let row := F120.rowOf owner table real simRest
      let tape := (rd.proj row seed).publicTape
      LevelSelfColl (F120.slotSys owner real (replaceSeed simRest owner seed)) table 0 →
      ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        F120.leafCoord (tape k).tc p₁ ≠ F120.leafCoord (tape k).tc p₂ ∧
        (tape k).tr (F120.leafCoord (tape k).tc p₁) =
        (tape k).tr (F120.leafCoord (tape k).tc p₂)) ∧
    (∀ (owner : Fin calls) table real sim,
      let d := td.draw table real sim
      (LeafHitAtD HonestCall.Draw.oracle
          (fun d' k => ShownByD (simJournal T Env () C d') k)
          (fun d' k a => InstalledBy (simJournal T Env () C d') k a)
          AspisRR.RealReuseKS.RootShape
          (fun d' k => patchesBeforeCall (simJournal T Env () C d') k)
          (tableCall prm T rd Env C) owner.val d →
        LevelPriorHit (F120.slotSys owner real sim) table 0) ∧
      (¬ SlotStale (F120.slotSys owner real sim) table →
        NodeHitAtD HonestCall.Draw.oracle
          (fun d' k => ShownByD (simJournal T Env () C d') k)
          (fun d' k a => InstalledBy (simJournal T Env () C d') k a)
          AspisRR.RealReuseKS.RootShape
          (fun d' k => patchesBeforeCall (simJournal T Env () C d') k)
          (tableCall prm T rd Env C) owner.val d →
        ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
          (F120.slotSys owner real sim).nodeAddrAt defaultState table p h ∈
            (F120.slotSys owner real sim).earlierPatches table)) :=
  let F120 := table_slot_facts_120 prm T rd hBytesInj hCardState Env C extra D calls Nr
    defaultState td defaultRow defaultView b S I hdom hCardLt hNr hCalls hBudget hReads hcap
    hOpenLen hMatch hExecTree hLeafCarrier
  ⟨F120.hCallsBelow, F120.hAdaptive, F120.hPriorLen, F120.hPatchLen,
    F120.hOwnerCausal, F120.hLeafSelfColl, F120.hHitCover⟩

end TableBundle
end AspisRR.TableGlue

#check @AspisRR.TableGlue.TableSlotFacts
#check @AspisRR.TableGlue.table_slot_facts
#check @AspisRR.TableGlue.table_slot_facts_120
#check @AspisRR.TableGlue.table_slot_facts_conj_120
#print axioms AspisRR.TableGlue.table_slot_facts
#print axioms AspisRR.TableGlue.table_slot_facts_120
#print axioms AspisRR.TableGlue.table_slot_facts_conj_120
