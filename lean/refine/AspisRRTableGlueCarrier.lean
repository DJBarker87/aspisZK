import AspisRRTableB4Defs
import RplSwapBoundFinal

/-! Table-provider finite carrier (`tbl8`, Part 1):
`tableAttemptCarrier`, `tableFullCarrier`, and discharge of `attemptAddressCarrier ⊆ dom`,
`extra ⊆ dom`, `hD_nodes`, `hD_leaves` (from per-row `RowLeafAddrsInAttemptCarrier`),
and `Nr + calls * Pcap < dom.card` (for `Nr + calls * Pcap < 2 ^ 512`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableGlue

open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P PTOP.ComposeStaged32P
open PTOP.ComposeTerminal31P PTOP.ComposeInstance42P PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.T1AssemblyPivot PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open ManySpend ManySpend.PublicSampler ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open AspisRR.Table AspisRR.TableB4

attribute [local irreducible] callDraw execute treeTasks

section TableCarrier
variable {pivot : Fin 10 → Bool} {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {m : Nat} (prm : Fin m → RowParams pivot F E)

/-- Per-row leaf-address carrier premise matching `AspisRR.SeamCarrier.LeafAddrsInAttemptCarrier`
(discharged at each row by `ManySpend.MultiRpl.Openings.row_leafAddrsInAttemptCarrier`). -/
def RowLeafAddrsInAttemptCarrier (p : RowParams pivot F E) : Prop :=
  ∀ v pc dig tape j pub replay,
    rowCallDraw p v pc dig tape = .inr (some (j, pub, replay)) →
    ∀ q ∈ pub.openings, ∀ t : Fin 3,
      AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
        (opening q t).leaf.payload (opening q t).leaf.salt ∈
        ManySpend.Rpl.attemptAddressCarrier pivot p.g p.base p.words p.tower p.ext p.terminal
          p.queryPoint p.foldPoint

/-- Union over all table rows `row : Fin m` of `ManySpend.Rpl.attemptAddressCarrier`. -/
def tableAttemptCarrier : Finset Bytes :=
  Finset.univ.biUnion fun row : Fin m =>
    ManySpend.Rpl.attemptAddressCarrier pivot (prm row).g (prm row).base (prm row).words
      (prm row).tower (prm row).ext (prm row).terminal (prm row).queryPoint (prm row).foldPoint

/-- Unified table carrier: union of per-row attempt carriers, all `2^512` Merkle node addresses
`allNodeAddrsT`, and an extra finite set `extra` (e.g. campaign lazy-sampling carrier). -/
def tableFullCarrier (extra : Finset Bytes) : Finset Bytes :=
  tableAttemptCarrier prm ∪ allNodeAddrsT ∪ extra

theorem attemptAddressCarrier_subset_of_tableFullCarrier
    (extra dom : Finset Bytes) (hdom : tableFullCarrier prm extra ⊆ dom) (row : Fin m) :
    ManySpend.Rpl.attemptAddressCarrier pivot (prm row).g (prm row).base (prm row).words
      (prm row).tower (prm row).ext (prm row).terminal (prm row).queryPoint (prm row).foldPoint ⊆
      dom := by
  intro a ha
  apply hdom
  apply Finset.mem_union_left
  apply Finset.mem_union_left
  exact Finset.mem_biUnion.mpr ⟨row, Finset.mem_univ row, ha⟩

theorem extra_subset_of_tableFullCarrier
    (extra dom : Finset Bytes) (hdom : tableFullCarrier prm extra ⊆ dom) :
    extra ⊆ dom :=
  Finset.Subset.trans Finset.subset_union_right hdom

theorem hD_nodes_of_tableFullCarrier
    (extra dom : Finset Bytes) (hdom : tableFullCarrier prm extra ⊆ dom) :
    ∀ l r : State, AspisRR.BlitzB2cW2.node l r ∈ dom := by
  intro l r
  have hsub : allNodeAddrsT ⊆ dom :=
    Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hdom
  apply hsub
  simp only [allNodeAddrsT, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨(l, r), rfl⟩

theorem hD_leaves_of_tableFullCarrier
    (extra dom : Finset Bytes) (hdom : tableFullCarrier prm extra ⊆ dom)
    (hLeafCarrier : ∀ row : Fin m, RowLeafAddrsInAttemptCarrier (prm row)) :
    ∀ (row : Fin m) v pc dig tape j pub replay,
      rowCallDraw (prm row) v pc dig tape = .inr (some (j, pub, replay)) →
      ∀ q ∈ pub.openings, ∀ t : Fin 3,
        AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag
          (opening q t).leaf.payload (opening q t).leaf.salt ∈ dom :=
  fun row v pc dig tape j pub replay hcd q hq t =>
    attemptAddressCarrier_subset_of_tableFullCarrier prm extra dom hdom row
      (hLeafCarrier row v pc dig tape j pub replay hcd q hq t)

theorem hD_card_of_tableFullCarrier
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (hCardState : Fintype.card State = 2 ^ 256)
    (extra dom : Finset Bytes) (hdom : tableFullCarrier prm extra ⊆ dom)
    (Nr calls Pcap : Nat) (hlt : Nr + calls * Pcap < 2 ^ 512) :
    Nr + calls * Pcap < dom.card := by
  have hsub : allNodeAddrsT ⊆ dom :=
    Finset.Subset.trans (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hdom
  have hcard : allNodeAddrsT.card = 2 ^ 512 := by
    rw [card_allNodeAddrsT hBytesInj, hCardState, ← Nat.pow_add]
  exact lt_of_lt_of_le (hcard ▸ hlt) (Finset.card_le_card hsub)

end TableCarrier
end AspisRR.TableGlue

#check @AspisRR.TableGlue.tableFullCarrier
#check @AspisRR.TableGlue.hD_nodes_of_tableFullCarrier
#check @AspisRR.TableGlue.hD_leaves_of_tableFullCarrier
#check @AspisRR.TableGlue.hD_card_of_tableFullCarrier
#print axioms AspisRR.TableGlue.hD_nodes_of_tableFullCarrier
#print axioms AspisRR.TableGlue.hD_leaves_of_tableFullCarrier
#print axioms AspisRR.TableGlue.hD_card_of_tableFullCarrier
