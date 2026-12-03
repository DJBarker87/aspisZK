import AspisRRTableAbsLabels
import AspisRRSeamGeneric

/-! Table-provider coin-target inclusion (`tbl5`):
under `CallsBelow n C`, every `fixedCallTargets` state of every row at a delivered call
`owner` belongs to `coinTargets n (absLabels prm T rd) extra d`.
Imports ONLY `AspisRRTableAbsLabels` and `AspisRRSeamGeneric` (no `TableB4Call`, no `FixDRoot`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap
open AspisRR.SplitA AspisRR.Seam.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root
open AspisRR.Table

section TableRootTgt

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall

/-- Every row's `fixedCallTargets` at a delivered call `owner` belongs to
`coinTargets n (absLabels prm T rd) extra d` under `CallsBelow n C`. -/
theorem fixedCallTargets_mem_coinTargets_absLabels
    (Env : HonestCall.Environment AspisRR.Public (ManySpend.Witness F) RplWire Bytes State Unit TSeed)
    (C : HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State Unit)
    (n : Nat) (extra : List State)
    (hCalls : CallsBelow n C)
    (d : HonestCall.Draw Unit Bytes State TSeed) (H : Bytes → State) (owner : Nat)
    (hshown : ShownByD (simJournal T Env () C { d with oracle := H }) owner)
    (rIdx : Fin m) :
    let p := prm rIdx
    ∀ y ∈ fixedCallTargets pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
      p.queryPoint p.foldPoint (rd.proj rIdx (d.simSamplerCoins owner)).publicTape,
      y ∈ AspisRR.FixB.coinTargets n (absLabels prm T rd) extra d := by
  have hlt : owner < n :=
    callsBelow_of_shownByD T Env () n C hCalls { d with oracle := H } owner hshown
  dsimp only
  intro y hy
  unfold AspisRR.FixB.coinTargets
  exact List.mem_append.mpr (Or.inr
    (List.mem_flatMap.mpr ⟨⟨owner, hlt⟩, List.mem_finRange ⟨owner, hlt⟩,
      fixedCallTargets_mem_absLabels prm T rd owner
        (d.simSamplerCoins owner) (d.simCodeCoins owner) rIdx y hy⟩))

end TableRootTgt

#check @fixedCallTargets_mem_coinTargets_absLabels
#print axioms fixedCallTargets_mem_coinTargets_absLabels

end AspisRR.TableRoot
