import AspisRRTableDispatch
import AspisRRTableB4Tree

/-! Abstract table-provider B4 seam, lightweight definitions (`tbl4`):
`TableDraw`, `tableDraw_update_oracle`, `rowCallDraw`, `pathTree`,
`RowCallDrawOpeningsMatch`, and `TableExecuteReceiptsMatchTreeValOn`.
No `AspisRRSeamGeneric` import, keeping `-M5000` headroom large. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Classical

namespace AspisRR.TableB4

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
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.B4
open ManySpend.PublicSampler ManySpend.PublicProvider
open AspisRR.Table

/-- Tree index `p / 22 : Fin 3` for a path index `p : Fin pathsPerCall`. -/
def pathTree (p : Fin pathsPerCall) : Fin 3 :=
  ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩

/-- Abstract draw interface for a table campaign law (`MultiRplLaw.drawOfInd` satisfies every
field by `rfl`). -/
structure TableDraw (D : Finset Bytes) (calls : Nat) (TSeed : Type) where
  draw : (↥D → State) → (Fin calls → TSeed) → (Fin calls → TSeed) →
    HonestCall.Draw Unit Bytes State TSeed
  outside : Bytes → State
  tailSeed : TSeed
  oracle_eq : ∀ table real sim q,
    (draw table real sim).oracle q = if h : q ∈ D then table ⟨q, h⟩ else outside q
  draw_table_eq : ∀ table₁ table₂ real sim,
    draw table₁ real sim = { draw table₂ real sim with oracle := (draw table₁ real sim).oracle }
  family_eq : ∀ table real sim, (draw table real sim).family = ()
  ownCoins_indep : ∀ t₁ t₂ r₁ r₂ s₁ s₂,
    (draw t₁ r₁ s₁).ownCoins = (draw t₂ r₂ s₂).ownCoins
  simSamplerCoins_eq : ∀ table real sim i,
    (draw table real sim).simSamplerCoins i = if h : i < calls then sim ⟨i, h⟩ else tailSeed
  simCodeCoins_eq : ∀ table real sim i,
    (draw table real sim).simCodeCoins i = if h : i < calls then sim ⟨i, h⟩ else tailSeed

theorem tableDraw_update_oracle {D : Finset Bytes} {calls : Nat} {TSeed : Type}
    (td : TableDraw D calls TSeed)
    (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → TSeed) :
    td.draw (Function.update table a w) real sim =
    { td.draw table real sim with
      oracle := Function.update (td.draw table real sim).oracle a.1 w } := by
  rw [td.draw_table_eq (Function.update table a w) table real sim]
  dsimp only
  congr 1
  funext q
  rw [td.oracle_eq]
  by_cases hqa : q = a.1
  · subst hqa; simp [Function.update, a.2]
  · by_cases hqD : q ∈ D
    · have hne : (⟨q, hqD⟩ : ↥D) ≠ a := fun h => hqa (congrArg Subtype.val h)
      simp [Function.update, hqa, hqD, hne, td.oracle_eq]
    · simp [Function.update, hqa, hqD, td.oracle_eq]

/-- Compact one-row `callDraw` wrapper (avoids repeating 13 dependent projections of `p`). -/
def rowCallDraw {pivot : Fin 10 → Bool} {F E : Type}
    [Field F] [Field E] [Fintype F] [Fintype E]
    (p : RowParams pivot F E) (v : PublicView) (pc : PC50) (dig : State) (tape : RowTape p) :=
  callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4 v pc dig id tape

/-- Named one-row provider bridge matching `AspisRR.Seam3.Provider.CallDrawOpeningsMatch` at `p`. -/
def RowCallDrawOpeningsMatch {pivot : Fin 10 → Bool} {F E : Type}
    [Field F] [Field E] [Fintype F] [Fintype E] (p : RowParams pivot F E) : Prop :=
  ∀ v pc dig tape j pub replay,
    rowCallDraw p v pc dig tape = .inr (some (j, pub, replay)) →
    pub.openings.length ≤ 22 ∧
    ∀ (pIdx : Fin pathsPerCall) (hpos : 0 < pub.openings.length),
      let t : Fin 3 := pathTree pIdx
      let qIdx : Nat := (pIdx.val % 22) % pub.openings.length
      let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
      let qs := (decodePublic40 (publicTCReader (tape j).tc)).queries
      let q := qs.getD (pIdx.val % 22) 0
      (pIdx.val % 22 < pub.openings.length →
        o.position = (if t.val = 0 then q else if t.val = 1 then q else q / 4) ∧
        o.leaf.salt = (tape j).tr (rplLeafCoordT (tape j).tc pIdx)) ∧
      (∀ (pIdx' : Fin pathsPerCall),
        let qIdx' := (pIdx'.val % 22) % pub.openings.length
        let t' : Fin 3 := pathTree pIdx'
        let o' := opening (pub.openings[qIdx']'(Nat.mod_lt _ hpos)) t'
        (t.val, o.position) ≠ (t'.val, o'.position) →
        rplLeafCoordT (tape j).tc pIdx ≠ rplLeafCoordT (tape j).tc pIdx' ∧
        o.leaf.salt = (tape j).tr (rplLeafCoordT (tape j).tc pIdx) ∧
        o'.leaf.salt = (tape j).tr (rplLeafCoordT (tape j).tc pIdx'))

/-- Named bridge connecting `execute K (treeTasks pub) before` receipts to `treeNodeAddrT`
for valid publications (matches `AspisRR.Seam3.Provider.ExecuteReceiptsMatchTreeValOn`). -/
def TableExecuteReceiptsMatchTreeValOn : Prop :=
  ∀ (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication) (l r : State),
    (∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX) →
    LeafCoherent pub →
    (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
      (execute K (treeTasks pub) before).2.map Prod.snd →
    ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
      q ∈ pub.openings ∧
      AspisRR.BlitzB2cW2.node l r =
        treeNodeAddrT K pub before (k.val + 1) t ((opening q t).position / 2 ^ (k.val + 1))

end AspisRR.TableB4

#check @AspisRR.TableB4.TableDraw
#check @AspisRR.TableB4.tableDraw_update_oracle
#print axioms AspisRR.TableB4.tableDraw_update_oracle
