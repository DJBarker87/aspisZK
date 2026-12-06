import AspisRRTableB4Call
import AspisRRTableRowInv

/-! Table-provider inventory core (`tbl5`):
connects `tableCallS` (via `table_shown_call_decomp`) to the per-row coin-only
inventory `rowInv1408` (`≤ 1408`), without importing `AspisRRFixERoot` or `AspisRRFixDRoot`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableRoot

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap
open AspisRR.SplitA AspisRR.Seam.Generic
open ManySpend ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2
open AspisRR.Table AspisRR.TableB4

section TableInvCore

variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)
variable {TSeed Sample TSim : Type}
variable (T : ProgProvider Unit AspisRR.Public (ManySpend.Witness F) ManySpend.Request RplWire Bytes State
  Unit WalletStore WalletStore TSeed Sample TSim)
variable (rd : RowDispatch prm T)

attribute [local irreducible] callDraw execute treeTasks ManySpend.Rpl.Root.rplRootCall tableCall

/-- Row-indexed coin-only inventory for abstract table provider `T` (`≤ 1408` per row,
independent of oracle `H`). -/
def tableInvOf1408 (n : Nat) (d : DrawT TSeed) (owner : Fin n) (row : Fin m) (k : Fin 3) :
    Finset (Fin (2^18)) :=
  rowInv1408 (prm row) (rd.proj row (d.simSamplerCoins owner.val)) k

theorem tableInvOf1408_card_le (n : Nat) (d : DrawT TSeed) (owner : Fin n) (row : Fin m)
    (k : Fin 3) :
    (tableInvOf1408 prm T rd n d owner row k).card ≤ 1408 :=
  rowInv1408_card_le (prm row) (rd.proj row (d.simSamplerCoins owner.val)) k

theorem table_opened_subset_inv1408
    (Env : EnvT F TSeed) (C : CampT F) (n : Nat)
    (d : DrawT TSeed) (H : Bytes → State) (owner : Fin n) (k : Fin 3) (addr : Bytes)
    (hshown : ShownByD (simJournal T Env () C { d with oracle := H }) owner.val)
    (hinst : InstalledBy (simJournal T Env () C { d with oracle := H }) owner.val addr)
    (hroot : AspisRR.RealReuseKS.RootShape addr) :
    ∃ row : Fin m,
      ManySpend.Rpl.Root2.pullback k.val
        (tableCallS prm T rd Env C { d with oracle := H } H owner.val addr).opened ⊆
        tableInvOf1408 prm T rd n d owner row k := by
  obtain ⟨h, j, pub, replay, t, _, _, _, hdraw, hrc, _, _⟩ :=
    table_shown_call_decomp prm T rd Env C d H owner.val addr hshown hinst hroot
  let dH := { d with oracle := H }
  let z := callPrefixRun T Env () C owner.val dH
  let x := T.base.publicOf d.family h.c h.r
  let row := rd.lookup x
  refine ⟨row, ?_⟩
  have hsub := row_opened_subset_rowInv1408 (prm row) x h.ss
    (rd.proj row (d.simSamplerCoins owner.val)) H z.final j pub replay hdraw t k
  have hopen : (tableCallS prm T rd Env C dH H owner.val addr).opened =
      (tableCall prm T rd Env C dH H owner.val addr).opened := rfl
  exact Eq.mpr
    (congrArg (fun s => ManySpend.Rpl.Root2.pullback k.val s ⊆
      tableInvOf1408 prm T rd n d owner row k)
      (Eq.trans hopen (congrArg ManySpend.Rpl.Root.ProviderRootCall.opened hrc)))
    hsub

end TableInvCore

#check @tableInvOf1408_card_le
#check @table_opened_subset_inv1408
#print axioms tableInvOf1408_card_le
#print axioms table_opened_subset_inv1408

end AspisRR.TableRoot
