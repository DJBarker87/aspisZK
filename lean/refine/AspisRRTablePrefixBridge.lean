import AspisRRTablePrefixDefs
import AspisRRTableB4Call

/-! Abstract table-provider prefix bridge to `simJournal` (`tbl7`, Part 5):
for a shown, root-shaped, installed call of an abstract table provider `T` with
`RowDispatch prm T` and `TableDraw D calls TSeed`, `tablePubInfo` produces
`some (j, pub, replay, before)` with the exact same `(j, pub, replay, before)` as
`table_shown_call_decomp`, and `(patchesBeforeCall J owner.val).map Prod.fst`
equals `tableEarlierPatchesOf`. -/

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
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.RealCoupling AspisRR.RealSimSplit
open AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open AspisRR.Seam.Generic AspisRR.Seam3.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4 ManySpend.Rpl.Root
open AspisRR.Table AspisRR.TableB4

attribute [local irreducible] callDraw execute treeTasks

section PrefixBridge
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

/-- Bridge from a shown, root-shaped, installed call in `simJournal` (via `table_shown_call_decomp`)
to `tablePubInfo`, `tableDigOf`, and `tableEarlierPatchesOf`. -/
theorem table_shown_call_prefix_bridge
    (Env : EnvP F TSeed) (C : CampP F) {D : Finset Bytes} {calls : Nat}
    (td : TableDraw D calls TSeed)
    (owner : Fin calls) (table : ↥D → State) (real sim : Fin calls → TSeed)
    (addr : Bytes)
    (hshown : ShownByD (simJournal T Env () C (td.draw table real sim)) owner.val)
    (hinst : InstalledBy (simJournal T Env () C (td.draw table real sim)) owner.val addr)
    (hroot : AspisRR.RealReuseKS.RootShape addr) :
    let d := td.draw table real sim
    let J := simJournal T Env () C d
    let z := callPrefixRun T Env () C owner.val d
    ∃ (h : Halt AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit WalletStore WalletStore)
      (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
      (replay : List (Bytes × State)) (t : Fin 3),
      z.result = .inr h ∧
      @decide (T.base.allowed h.c h.r) (T.base.allowedDecidable h.c h.r) = true ∧
      patchesBeforeCall J owner.val = z.final.patches ∧
      (patchesBeforeCall J owner.val).map Prod.fst =
        tableEarlierPatchesOf T Env C td owner table real sim ∧
      let x := T.base.publicOf d.family h.c h.r
      let row := rd.lookup x
      let p := prm row
      let v := adapterView p.variant p.available x h.ss
      let rseed := rd.proj row (sim owner)
      let O := effective z.final.patches d.oracle
      let dig := O x.pubBytes
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (rseed.publicTape j).tc)).queries)
        (rseed.publicTape j).tr
      let after := (execute O (treeTasks pub) before).1
      tableDigOf T Env C td owner table real sim = dig ∧
      tablePubInfo prm T rd Env C td owner table real sim = some (j, pub, replay, before) ∧
      rowCallDraw p v rseed.simCoins dig rseed.publicTape = .inr (some (j, pub, replay)) ∧
      tableCall prm T rd Env C d d.oracle owner.val addr =
        ManySpend.Rpl.Root.rplRootCall pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
          p.queryPoint p.foldPoint rseed.publicTape j pub d.oracle z.final t ∧
      addr = (rootPatch after t).1 ∧
      (progEval O (T.simulateP.code owner.val h.c h.r x
        (rd.simOf (sim owner)) h.ss (d.simCodeCoins owner.val))).1 =
        (x.pubBytes, dig) :: (execute O (treeTasks pub) before).2.map Prod.snd := by
  let d := td.draw table real sim
  have hseed : d.simSamplerCoins owner.val = sim owner := by
    dsimp only [d]
    rw [td.simSamplerCoins_eq, dif_pos owner.isLt]
  obtain ⟨h, j, pub, replay, t, hres, hal, hpatches, hcd, hcall, haddr, hprog⟩ :=
    table_shown_call_decomp prm T rd Env C d d.oracle owner.val addr hshown hinst hroot
  have hcd' : rowCallDraw (prm (rd.lookup (T.base.publicOf d.family h.c h.r)))
      (adapterView (prm (rd.lookup (T.base.publicOf d.family h.c h.r))).variant
        (prm (rd.lookup (T.base.publicOf d.family h.c h.r))).available
        (T.base.publicOf d.family h.c h.r) h.ss)
      (rd.proj (rd.lookup (T.base.publicOf d.family h.c h.r)) (sim owner)).simCoins
      (effective (callPrefixRun T Env () C owner.val d).final.patches d.oracle
        (T.base.publicOf d.family h.c h.r).pubBytes)
      (rd.proj (rd.lookup (T.base.publicOf d.family h.c h.r)) (sim owner)).publicTape =
      .inr (some (j, pub, replay)) := by
    rw [← hseed]
    exact hcd
  have hdig : tableDigOf T Env C td owner table real sim =
      effective (callPrefixRun T Env () C owner.val d).final.patches d.oracle
        (T.base.publicOf d.family h.c h.r).pubBytes := by
    unfold tableDigOf
    dsimp only
    rw [hres]
    dsimp only
    rw [hal]
    simp only [↓reduceIte]
    rfl
  have hpub : tablePubInfo prm T rd Env C td owner table real sim =
      some (j, pub, replay,
        finiteReader
          (publicTRPositions (decodePublic40 (publicTCReader
            ((rd.proj (rd.lookup (T.base.publicOf d.family h.c h.r)) (sim owner)).publicTape j).tc)).queries)
          ((rd.proj (rd.lookup (T.base.publicOf d.family h.c h.r)) (sim owner)).publicTape j).tr) := by
    unfold tablePubInfo
    dsimp only
    rw [hres]
    dsimp only
    rw [hal]
    simp only [↓reduceIte]
    rw [hcd']
  have hmap : (patchesBeforeCall (simJournal T Env () C d) owner.val).map Prod.fst =
      tableEarlierPatchesOf T Env C td owner table real sim := by
    unfold tableEarlierPatchesOf
    rw [hpatches]
  rw [hseed] at hcall haddr hprog
  exact ⟨h, j, pub, replay, t, hres, hal, hpatches, hmap, hdig, hpub, hcd', hcall, haddr, hprog⟩

end PrefixBridge

end AspisRR.TablePrefix

#check @AspisRR.TablePrefix.table_shown_call_prefix_bridge
#print axioms AspisRR.TablePrefix.table_shown_call_prefix_bridge
