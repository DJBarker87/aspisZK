import AspisRRTableDispatch
import RplRootData

/-! Row-local raw-log extraction helper (`tbl3`):
minimal imports (`AspisRRTableDispatch`, `RplRootData` only), so `published_own_eq` and
`reads_tail_eq_childOf` rewrites run with gigabytes of headroom below `-M5000`.
Consumed in 100% pure term mode by `AspisRRTableAbsRoot`. -/

set_option autoImplicit false
set_option linter.all false
noncomputable section
open Classical

namespace AspisRR.Table

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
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

section RowRaw

variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool}

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Every below-root own-path read of `rplRootCall` is logged by `execute O (treeTasks pub) before`. -/
theorem row_own_below_exec (p : RowParams pivot F E) (x : AspisRR.Public) (ss : WalletStore)
    (seed : RowSeed p) (H : Bytes → State) (final : OracleState Bytes State)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (hdraw : callDraw pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
        p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
        (adapterView p.variant p.available x ss) seed.simCoins
        (effective final.patches H x.pubBytes) id seed.publicTape = .inr (some (j, pub, replay)))
    (t : Fin 3) (a : Bytes)
    (hown : let rc := ManySpend.Rpl.Root.rplRootCall pivot p.g p.base p.words p.layout p.tower p.ext
              p.terminal p.queryPoint p.foldPoint seed.publicTape j pub H final t
            ∃ op ∈ rc.ownPaths, a ∈ Opening.reads node rc.oracle op) :
    let O := effective final.patches H
    let before := finiteReader
      (publicTRPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries)
      (seed.publicTape j).tr
    (a, O a) ∈ (execute O (treeTasks pub) before).2.map Prod.snd := by
  dsimp only at hown ⊢
  let O := effective final.patches H
  let before := finiteReader
    (publicTRPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries)
    (seed.publicTape j).tr
  let after := (execute O (treeTasks pub) before).1
  obtain ⟨op, hop, ha⟩ := hown
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hop
  have hp0' : p0 ∈ own after pub t := by
    rwa [published_own_eq] at hp0
  have ha_tail : a ∈ (Opening.reads node O p0).tail := by
    rw [ManySpend.Rpl.Root.reads_tail_eq_childOf]
    exact ha
  have hbounded := callDraw_bounded pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
    (adapterView p.variant p.available x ss) seed.simCoins (O x.pubBytes) seed.publicTape
    j pub replay hdraw
  have hcoh := callDraw_leaf_coherent pivot p.g p.base p.words p.layout p.tower p.ext p.terminal
    p.queryPoint p.foldPoint p.earlyGuard p.traceGuard p.guard4
    (adapterView p.variant p.available x ss) seed.simCoins (O x.pubBytes) seed.publicTape
    j pub replay hdraw
  have haux : (a, O a) ∈ aux O before pub t :=
    own_below_logged O before pub hbounded hcoh t p0 hp0' a ha_tail
  obtain ⟨e, he, heq⟩ := List.mem_map.mp haux
  exact List.mem_map.mpr ⟨e, (List.mem_filter.mp he).1, heq⟩

end RowRaw

#check @row_own_below_exec
#print axioms row_own_below_exec

end AspisRR.Table
