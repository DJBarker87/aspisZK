import AspisRRTableB4Call
import AspisRRTableRowRaw

/-! Table-provider guarded raw-log embedding (`tbl5`, Conjunct 4 of `ProviderRootDataCleanS`):
minimal imports (`AspisRRTableB4Call`, `AspisRRTableRowRaw` only; zero `AspisRRFixDRoot` or
`AspisRRTableAbsLabels`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.BlitzAll5 (progOf)
open AspisRR.BlitzAll7 (journalBeforeCall patchesBeforeCall)
open AspisRR.SplitA AspisRR.Seam.Generic
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4

section TableRootRaw

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

private theorem rplRootCall_oracle (pRow : RowParams pivot F E)
    (tape : RowTape pRow) (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (H : Bytes → State) (final : OracleState Bytes State) (t : Fin 3) :
    (ManySpend.Rpl.Root.rplRootCall pivot pRow.g pRow.base pRow.words pRow.layout pRow.tower
      pRow.ext pRow.terminal pRow.queryPoint pRow.foldPoint tape j pub H final t).oracle =
      effective final.patches H := rfl

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall tableCall

/-- Guarded `hRawLog` for abstract table provider `T` with `RowDispatch prm T`:
under `hver` and `subEvents (entries (journalBeforeCall owner J)) < kSub`, every unpatched
below-root own-path read of `tableCallS` is logged in `(eval H (progOf ... kSub d)).1`. -/
theorem table_hRawLog_guarded
    (Env : EnvT F TSeed)
    (D : Decoder) (toIn : RplWire → AspisR1.OraclePortStoredExperimentC4.Input)
    (hver : ∀ p, Env.verify p = verifyI D (toIn p))
    (C : CampT F) (pad : AspisR1.OraclePortStoredExperimentC4.Input) (kSub : Nat)
    (d : DrawT TSeed) (H : Bytes → State) (owner : Nat) (addr : Bytes)
    (hshown : ShownByD (simJournal T Env () C { d with oracle := H }) owner)
    (hinst : InstalledBy (simJournal T Env () C { d with oracle := H }) owner addr)
    (hroot : AspisRR.RealReuseKS.RootShape addr)
    (hsub : subEvents (entries (journalBeforeCall owner (simJournal T Env () C { d with oracle := H }))) < kSub) :
    let dH := { d with oracle := H }
    let J := simJournal T Env () C dH
    let rc := tableCallS prm T rd Env C dH H owner addr
    ∀ p ∈ rc.ownPaths,
    ∀ a ∈ Opening.reads node rc.oracle p,
    findPatch (patchesBeforeCall J owner) a = none →
      (a, rc.oracle a) ∈ (eval H (progOf T Env () D toIn C pad kSub d)).1 := by
  dsimp only
  let dH := { d with oracle := H }
  let J := simJournal T Env () C dH
  let z := callPrefixRun T Env () C owner dH
  obtain ⟨h, j, pub, replay, t, hres, hal, hpatches, hdraw, hrc, _, hzC1⟩ :=
    table_shown_call_decomp prm T rd Env C d H owner addr hshown hinst hroot
  let x := T.base.publicOf d.family h.c h.r
  let row := rd.lookup x
  let pRow := prm row
  let rseed := rd.proj row (d.simSamplerCoins owner)
  let O := effective z.final.patches H
  let rrc := ManySpend.Rpl.Root.rplRootCall pivot pRow.g pRow.base pRow.words pRow.layout pRow.tower
    pRow.ext pRow.terminal pRow.queryPoint pRow.foldPoint rseed.publicTape j pub H z.final t
  have hrcS : tableCallS prm T rd Env C dH H owner addr = toSoundnessCallT rrc :=
    congrArg toSoundnessCallT hrc
  intro op hop a ha hnone
  rw [hrcS] at hop ha ⊢
  have hexec := row_own_below_exec pRow x h.ss rseed H z.final j pub replay hdraw t a ⟨op, hop, ha⟩
  have hmem_zC : (a, O a) ∈ (progEval O (T.simulateP.code owner h.c h.r x
      (rd.simOf (d.simSamplerCoins owner)) h.ss (d.simCodeCoins owner))).1 :=
    Eq.mpr (congrArg ((a, O a) ∈ ·) hzC1) (List.mem_cons_of_mem _ hexec)
  have hprog := simCall_unpatched_read_in_progOf T Env () D toIn hver C pad kSub owner d H h hres hal hsub
  dsimp only at hprog
  have hOeq : effective (patchesBeforeCall J owner) H = O :=
    congrArg (fun ps => effective ps H) hpatches
  rw [hOeq, rd.sampler_eq owner h.c h.r x h.ss (d.simSamplerCoins owner)] at hprog
  have hres_pair := hprog a (O a) (Or.inr hmem_zC) hnone
  have hOrc : (toSoundnessCallT rrc).oracle a = O a :=
    congrFun (rplRootCall_oracle pRow rseed.publicTape j pub H z.final t) a
  rw [hOrc, hres_pair.1]
  exact hres_pair.2

end TableRootRaw

#check @table_hRawLog_guarded
#print axioms table_hRawLog_guarded

end AspisRR.TableRoot
