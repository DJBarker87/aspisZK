import AspisRRTableB4Row
import AspisRRSeamGeneric

/-! Abstract table-provider B4 seam, Part 1 (`tbl4`):
`tableCall`, `tableCallS`, and `table_shown_call_decomp` for an abstract
table provider `T` equipped with `RowDispatch prm T` (no `MultiRpl` or
`AspisRRSeam2Call` import). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableB4

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap
open AspisRR.BlitzAll7 (patchesBeforeCall)
open AspisRR.SplitA AspisRR.Seam.Generic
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
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table

abbrev DrawT (TSeed : Type) :=
  HonestCall.Draw Unit Bytes State TSeed

abbrev EnvT (F TSeed : Type) :=
  HonestCall.Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed

abbrev CampT (F : Type) :=
  HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit

def toSoundnessCallT (rc : ManySpend.Rpl.Root.ProviderRootCall) :
    AspisRR.BlitzAll5.ProviderRootCall where
  root := rc.root
  left := rc.left
  right := rc.right
  auxiliary := rc.auxiliary
  ownPaths := rc.ownPaths
  opened := rc.opened
  oracle := rc.oracle

def defaultTableCall : ManySpend.Rpl.Root.ProviderRootCall where
  root := 0
  left := .sealed 0
  right := .sealed 0
  auxiliary := []
  ownPaths := []
  opened := ∅
  oracle := fun _ => 0

theorem progEval_eq_evalProg {Q A R : Type} (O : Q → A) (p : HonestCall.Program Q A R) :
    progEval O p = evalProg O p := by
  induction p with
  | done r => rfl
  | ask q next ih => simp [progEval, evalProg, ih (O q)]

section TableCall

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- Root call of a publishing call of an abstract table provider `T` with `RowDispatch prm T`,
read off `simJournal` via `callPrefixRun` at the row `rd.lookup x` fixed by the prefix. -/
def tableCall (Env : EnvT F TSeed) (C : CampT F) (d : DrawT TSeed)
    (H : Bytes → State) (owner : Nat) (addr : Bytes) :
    ManySpend.Rpl.Root.ProviderRootCall :=
  let dH := { d with oracle := H }
  let z := callPrefixRun T Env () C owner dH
  match z.result with
  | .inl _ => defaultTableCall
  | .inr h =>
    let x := T.base.publicOf d.family h.c h.r
    let row := rd.lookup x
    let p := prm row
    let v := adapterView p.variant p.available x h.ss
    let rseed := rd.proj row (d.simSamplerCoins owner)
    let dig := effective z.final.patches H x.pubBytes
    match callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        v rseed.simCoins dig id rseed.publicTape with
    | .inr (some (j, pub, _)) =>
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
        (rseed.publicTape j).tr
      let after := (execute (effective z.final.patches H) (treeTasks pub) before).1
      if ht : ∃ t : Fin 3, addr = (rootPatch after t).1 then
        ManySpend.Rpl.Root.rplRootCall pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
          p.queryPoint p.foldPoint rseed.publicTape j pub H z.final (Classical.choose ht)
      else defaultTableCall
    | _ => defaultTableCall

/-- Same root call packaged into the soundness-lane `AspisRR.BlitzAll5.ProviderRootCall`. -/
def tableCallS (Env : EnvT F TSeed) (C : CampT F) (d : DrawT TSeed)
    (H : Bytes → State) (owner : Nat) (addr : Bytes) :
    AspisRR.BlitzAll5.ProviderRootCall :=
  toSoundnessCallT (tableCall prm T rd Env C d H owner addr)

/-- Decomposition of a shown, root-shaped call of an abstract table provider `T`:
reduces `T.simulateP` via `RowDispatch` to the single-row `adapterProgram` at `row = rd.lookup x`. -/
theorem table_shown_call_decomp
    (Env : EnvT F TSeed) (C : CampT F) (d : DrawT TSeed)
    (H : Bytes → State) (owner : Nat) (addr : Bytes)
    (hshown : ShownByD (simJournal T Env () C { d with oracle := H }) owner)
    (hinst : InstalledBy (simJournal T Env () C { d with oracle := H }) owner addr)
    (hroot : AspisRR.RealReuseKS.RootShape addr) :
    let dH := { d with oracle := H }
    let J := simJournal T Env () C dH
    let z := callPrefixRun T Env () C owner dH
    ∃ (h : Halt AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit WalletStore WalletStore)
      (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State)) (t : Fin 3),
      z.result = .inr h ∧
      @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) = true ∧
      patchesBeforeCall J owner = z.final.patches ∧
      let x := T.base.publicOf d.family h.c h.r
      let row := rd.lookup x
      let p := prm row
      let v := adapterView p.variant p.available x h.ss
      let rseed := rd.proj row (d.simSamplerCoins owner)
      let O := effective z.final.patches H
      let dig := O x.pubBytes
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
        (rseed.publicTape j).tr
      let after := (execute O (treeTasks pub) before).1
      callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        v rseed.simCoins dig id rseed.publicTape =
        .inr (some (j, pub, replay)) ∧
      tableCall prm T rd Env C dH H owner addr =
        ManySpend.Rpl.Root.rplRootCall pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
          p.queryPoint p.foldPoint rseed.publicTape j pub H z.final t ∧
      addr = (rootPatch after t).1 ∧
      (progEval O (T.simulateP.code owner h.c h.r x
        (rd.simOf (d.simSamplerCoins owner)) h.ss (d.simCodeCoins owner))).1 =
        (x.pubBytes, dig) :: (execute O (treeTasks pub) before).2.map Prod.snd := by
  let dH := { d with oracle := H }
  let J := simJournal T Env () C dH
  let z := callPrefixRun T Env () C owner dH
  obtain ⟨h, hres, hal, hdel, hpatches, hpub_ex, hinst_mem⟩ :=
    simJournal_at_shownByD T Env () C owner dH hshown
  let x := T.base.publicOf d.family h.c h.r
  let row := rd.lookup x
  let p := prm row
  let rseed := rd.proj row (d.simSamplerCoins owner)
  let O := effective z.final.patches H
  have hsam_eval :
      progEval O (T.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner)) =
      ([], (rd.simOf (d.simSamplerCoins owner), h.ss)) := by
    rw [rd.sampler_eq]; rfl
  have hzC_eq :
      progEval O (T.simulateP.code owner h.c h.r x
        (rd.simOf (d.simSamplerCoins owner)) h.ss (d.simCodeCoins owner)) =
      let dig := O x.pubBytes
      let pA := adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        p.serialize p.variant p.available x h.ss rseed.simCoins rseed.publicTape dig
      ((x.pubBytes, dig) :: (evalProg O pA).1, (evalProg O pA).2) := by
    rw [progEval_eq_evalProg, rd.code_eq, rd.simProj_simOf]
    exact row_phases_evalProg p O owner h.c h.r x rseed.simCoins rseed.publicTape h.ss
      (rd.proj row (d.simCodeCoins owner))
  have h1 : (progEval O (T.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))).2.1 =
      rd.simOf (d.simSamplerCoins owner) := by rw [hsam_eval]
  have h2 : (progEval O (T.simulateP.sampler owner h.c h.r x h.ss (d.simSamplerCoins owner))).2.2 =
      h.ss := by rw [hsam_eval]
  have hpub_pA : ∃ pubw,
      (evalProg O (adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        p.serialize p.variant p.available x h.ss rseed.simCoins rseed.publicTape (O x.pubBytes))).2.1.1 =
      some pubw := by
    obtain ⟨pubw, hpubw⟩ := hpub_ex
    refine ⟨pubw, ?_⟩
    rw [h1, h2, hzC_eq] at hpubw
    exact hpubw
  have ha_pA : ∃ a, (addr, a) ∈
      (evalProg O (adapterProgram pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        p.serialize p.variant p.available x h.ss rseed.simCoins rseed.publicTape (O x.pubBytes))).2.1.2 := by
    obtain ⟨a, ha_mem⟩ := hinst_mem addr hinst
    refine ⟨a, ?_⟩
    rw [h1, h2, hzC_eq] at ha_mem
    exact ha_mem
  obtain ⟨j, pub, replay, ho, ht, hlog⟩ :=
    row_adapter_decomp p O x h.ss rseed.simCoins rseed.publicTape addr hroot hpub_pA ha_pA
  let t := Classical.choose ht
  have haddr : addr = (rootPatch (execute O (treeTasks pub)
      (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
        (rseed.publicTape j).tr)).1 t).1 := Classical.choose_spec ht
  refine ⟨h, j, pub, replay, t, hres, hal, hpatches, ho, ?_, haddr, ?_⟩
  · unfold tableCall
    have hdH_id : ({ dH with oracle := H } : DrawT TSeed) = dH := rfl
    rw [hdH_id]
    change (match z.result with
      | .inl _ => defaultTableCall
      | .inr h' => _) = _
    rw [hres]
    dsimp only
    rw [ho]
    dsimp only
    rw [dif_pos ht]
  · rw [hzC_eq]
    exact congrArg (fun l => (x.pubBytes, O x.pubBytes) :: l) hlog

end TableCall

end AspisRR.TableB4

set_option pp.maxSteps 20 in
#check @AspisRR.TableB4.tableCall
#check @AspisRR.TableB4.table_shown_call_decomp
#print axioms AspisRR.TableB4.table_shown_call_decomp
