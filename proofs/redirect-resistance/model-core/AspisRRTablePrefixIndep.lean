import AspisRRTablePrefixDefs

/-! Abstract table-provider prefix independence of `sim owner` (`tbl7`, Part 2):
under `replaceSeed simRest owner seed`, `callPrefixRun`, `callPrefixRawReads`,
`tablePriorReadsOf`, `tableEarlierPatchesOf`, `tableRowOf`, `tableViewOf`, and
`tableDigOf` are unchanged, and `tablePubInfo` depends on `seed` only through
`rowCallDraw` at the projected seed `rd.proj row seed`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TablePrefix

open HonestCall HonestCall.Rev2
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P
open PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open AspisRR.Seam.Generic AspisRR.Seam3.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Table AspisRR.TableB4

attribute [local irreducible] callDraw execute treeTasks

section PrefixIndep
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

theorem callPrefixRun_tableDraw_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    let d1 := td.draw table real (replaceSeed simRest owner seed)
    let d0 := td.draw table real simRest
    callPrefixRun T Env () C owner.val d1 = callPrefixRun T Env () C owner.val d0 ∧
    callPrefixRawReads T Env () C owner.val d1 = callPrefixRawReads T Env () C owner.val d0 := by
  intro d1 d0
  have hfam : d1.family = d0.family := rfl
  have hown : d1.ownCoins = d0.ownCoins :=
    td.ownCoins_indep table table real real (replaceSeed simRest owner seed) simRest
  have ht := pre_congr T T rfl Env d1 d0 hfam hown owner.val (fun m hm => by
    have hsam : d1.simSamplerCoins m = d0.simSamplerCoins m := by
      dsimp only [d1, d0]
      rw [td.simSamplerCoins_eq, td.simSamplerCoins_eq]
      split_ifs with hlt
      · unfold replaceSeed
        exact if_neg (fun heq => hm (congrArg Fin.val heq))
      · rfl
    have hcod : d1.simCodeCoins m = d0.simCodeCoins m := by
      dsimp only [d1, d0]
      rw [td.simCodeCoins_eq, td.simCodeCoins_eq]
      split_ifs with hlt
      · unfold replaceSeed
        exact if_neg (fun heq => hm (congrArg Fin.val heq))
      · rfl
    exact ⟨rfl, rfl, hsam, hcod⟩)
    C () T.base.initial T.base.simInitial 0 0 0
  have hor : d1.oracle = d0.oracle := funext fun q => by
    dsimp only [d1, d0]
    rw [td.oracle_eq, td.oracle_eq]
  unfold callPrefixRun callPrefixRawReads
  rw [ht, hor]
  exact ⟨rfl, rfl⟩

theorem tablePriorReadsOf_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    tablePriorReadsOf T Env C td owner table real (replaceSeed simRest owner seed) =
      tablePriorReadsOf T Env C td owner table real simRest := by
  have ⟨hpre, hraw⟩ := callPrefixRun_tableDraw_replaceSeed T Env C td owner table real simRest seed
  unfold tablePriorReadsOf
  dsimp only
  rw [hpre, hraw]

theorem tableEarlierPatchesOf_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    tableEarlierPatchesOf T Env C td owner table real (replaceSeed simRest owner seed) =
      tableEarlierPatchesOf T Env C td owner table real simRest := by
  unfold tableEarlierPatchesOf
  rw [(callPrefixRun_tableDraw_replaceSeed T Env C td owner table real simRest seed).1]

theorem tableRowOf_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultRow : Fin m)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    tableRowOf prm T rd Env C td defaultRow owner table real (replaceSeed simRest owner seed) =
      tableRowOf prm T rd Env C td defaultRow owner table real simRest := by
  have hpre := (callPrefixRun_tableDraw_replaceSeed T Env C td owner table real simRest seed).1
  unfold tableRowOf
  dsimp only
  rw [hpre]

theorem tableViewOf_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultView : PublicView)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    tableViewOf prm T rd Env C td defaultView owner table real (replaceSeed simRest owner seed) =
      tableViewOf prm T rd Env C td defaultView owner table real simRest := by
  have hpre := (callPrefixRun_tableDraw_replaceSeed T Env C td owner table real simRest seed).1
  unfold tableViewOf
  dsimp only
  rw [hpre]

theorem tableDigOf_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    tableDigOf T Env C td owner table real (replaceSeed simRest owner seed) =
      tableDigOf T Env C td owner table real simRest := by
  have hpre := (callPrefixRun_tableDraw_replaceSeed T Env C td owner table real simRest seed).1
  have hor : (td.draw table real (replaceSeed simRest owner seed)).oracle =
      (td.draw table real simRest).oracle := funext fun q => by
    rw [td.oracle_eq, td.oracle_eq]
  unfold tableDigOf
  dsimp only
  rw [hpre, hor]

theorem tablePubInfo_replaceSeed
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed : TSeed) :
    let d0 := td.draw table real simRest
    let z0 := callPrefixRun T Env () C owner.val d0
    tablePubInfo prm T rd Env C td owner table real (replaceSeed simRest owner seed) =
      match z0.result with
      | .inl _ => none
      | .inr h =>
        if @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) then
          let x := T.base.publicOf d0.family h.c h.r
          let row := rd.lookup x
          let p := prm row
          let v := adapterView p.variant p.available x h.ss
          let rseed := rd.proj row seed
          let dig := effective z0.final.patches d0.oracle x.pubBytes
          match rowCallDraw p v rseed.simCoins dig rseed.publicTape with
          | .inr (some (j, pub, replay)) =>
            let before := finiteReader
              (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
              (rseed.publicTape j).tr
            some (j, pub, replay, before)
          | _ => none
        else none := by
  have hpre := (callPrefixRun_tableDraw_replaceSeed T Env C td owner table real simRest seed).1
  have hor : (td.draw table real (replaceSeed simRest owner seed)).oracle =
      (td.draw table real simRest).oracle := funext fun q => by
    rw [td.oracle_eq, td.oracle_eq]
  have hown : replaceSeed simRest owner seed owner = seed := by simp [replaceSeed]
  unfold tablePubInfo
  dsimp only
  rw [hpre]
  cases (callPrefixRun T Env () C owner.val (td.draw table real simRest)).result with
  | inl _ => rfl
  | inr h =>
    dsimp only
    split_ifs
    · rw [hor, hown]
      let d0 := td.draw table real simRest
      let z0 := callPrefixRun T Env () C owner.val d0
      let x := T.base.publicOf d0.family h.c h.r
      let row := rd.lookup x
      let p := prm row
      let rseed := rd.proj row seed
      cases rowCallDraw p (adapterView p.variant p.available x h.ss) rseed.simCoins
          (effective z0.final.patches d0.oracle x.pubBytes) rseed.publicTape with
      | inl _ => rfl
      | inr opt =>
        cases opt with
        | none => rfl
        | some triple => rfl
    · rfl

theorem tablePubInfo_replaceSeed_eq_of_proj_eq
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed) (defaultRow : Fin m)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → TSeed) (seed₁ seed₂ : TSeed)
    (hproj : rd.proj (tableRowOf prm T rd Env C td defaultRow owner table real simRest) seed₁ =
      rd.proj (tableRowOf prm T rd Env C td defaultRow owner table real simRest) seed₂) :
    tablePubInfo prm T rd Env C td owner table real (replaceSeed simRest owner seed₁) =
      tablePubInfo prm T rd Env C td owner table real (replaceSeed simRest owner seed₂) := by
  rw [tablePubInfo_replaceSeed, tablePubInfo_replaceSeed]
  dsimp only
  cases hres : (callPrefixRun T Env () C owner.val (td.draw table real simRest)).result with
  | inl _ => rfl
  | inr h =>
    dsimp only
    have hrow : tableRowOf prm T rd Env C td defaultRow owner table real simRest =
        rd.lookup (T.base.publicOf (td.draw table real simRest).family h.c h.r) := by
      unfold tableRowOf; dsimp only; rw [hres]
    rw [hrow] at hproj
    rw [hproj]

end PrefixIndep

end AspisRR.TablePrefix

#check @AspisRR.TablePrefix.callPrefixRun_tableDraw_replaceSeed
#check @AspisRR.TablePrefix.tablePriorReadsOf_replaceSeed
#check @AspisRR.TablePrefix.tableEarlierPatchesOf_replaceSeed
#check @AspisRR.TablePrefix.tableRowOf_replaceSeed
#check @AspisRR.TablePrefix.tableViewOf_replaceSeed
#check @AspisRR.TablePrefix.tableDigOf_replaceSeed
#check @AspisRR.TablePrefix.tablePubInfo_replaceSeed
#check @AspisRR.TablePrefix.tablePubInfo_replaceSeed_eq_of_proj_eq
#print axioms AspisRR.TablePrefix.callPrefixRun_tableDraw_replaceSeed
#print axioms AspisRR.TablePrefix.tablePriorReadsOf_replaceSeed
#print axioms AspisRR.TablePrefix.tableEarlierPatchesOf_replaceSeed
#print axioms AspisRR.TablePrefix.tableRowOf_replaceSeed
#print axioms AspisRR.TablePrefix.tableViewOf_replaceSeed
#print axioms AspisRR.TablePrefix.tableDigOf_replaceSeed
#print axioms AspisRR.TablePrefix.tablePubInfo_replaceSeed
#print axioms AspisRR.TablePrefix.tablePubInfo_replaceSeed_eq_of_proj_eq
