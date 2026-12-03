import MultiProvider
import MultiRplLaw
import RplHiddenWSwapHit
import RplHiddenWFiberCore
import RplInstCallKInfoProps

/-! Fiber-indexed single-row swap (`fiberRowSwap`) on `multiTableTapeLaw` for
`ManySpend.MultiRpl.provider`: swaps only row `jr := Multi.lookup rows fallback x`
with the oracle table `↥dom → State`, leaving all other rows untouched. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

noncomputable section
open Classical
namespace ManySpend.MultiRpl.HiddenW

open scoped BigOperators
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open HonestCall HonestCall.Rev2
open ManySpend.FiniteLaw ManySpend.AdaptivePublic ManySpend.PrefixCandidates
open ManySpend.PublicProvider ManySpend.PublicSampler ManySpend.PublicCampaign
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplHiddenW
open ManySpend.FiniteTree ManySpend.TraceFold

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader Finset.univ attemptAddressCarrier

section FiberSwap
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
variable (dom : Finset Bytes) (outside : Bytes → State)

local notation "P_all" => MultiTable.protocols rows

def multiTableTapeLaw : Law ((↥dom → State) × (∀ k, Multi.TapeFor (P_all) k)) :=
  bind (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
    push (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes => (table, tapes)))

theorem multiTableTapeLaw_expectation
    (f : (↥dom → State) × (∀ k, Multi.TapeFor (P_all) k) → ℚ) :
    expectation (multiTableTapeLaw rows dom) f =
      expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
        expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes =>
          f (table, tapes))) := by
  simp only [multiTableTapeLaw, expectation_bind, expectation_push]

def fiberRowSwap
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (pc : PC50) (cr : CleanRec)
    (z : (↥dom → State) × (∀ j, Multi.TapeFor (P_all) j)) :
    (↥dom → State) × (∀ j, Multi.TapeFor (P_all) j) :=
  match cr.callKInfo with
  | some (x, ss_k, s_k, _) =>
    if x.pubBytes ∈ cr.reads then
      let jr := Multi.lookup rows fallback x
      let row := rows jr
      let P := P_all jr
      let res := selectedTapeSwap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
        (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss_k) pc
        (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (z.1, z.2 jr)
      (res.1, fun l => if h : l = jr then h ▸ res.2 else z.2 l)
    else z
  | none => z

theorem fiberRowSwap_mass
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (pc : PC50) (cr : CleanRec)
    (f : (↥dom → State) × (∀ j, Multi.TapeFor (P_all) j) → ℚ) :
    expectation (multiTableTapeLaw rows dom) (fun z => f (fiberRowSwap rows fallback dom outside hcover pc cr z)) =
      expectation (multiTableTapeLaw rows dom) f := by
  dsimp only [fiberRowSwap]
  cases hinfo : cr.callKInfo with
  | none => rfl
  | some info =>
    rcases info with ⟨x, ss_k, s_k, dig_k⟩
    by_cases hxr : x.pubBytes ∈ cr.reads
    · simp only [hxr, ite_true, multiTableTapeLaw_expectation]
      let jr := Multi.lookup rows fallback x
      let row := rows jr
      let P := P_all jr
      have hL : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
          expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes =>
            f (let res := selectedTapeSwap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
                P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
                (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                  (fun x _ => row.ready x) x ss_k) pc
                (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, tapes jr)
              (res.1, fun l => if h : l = jr then h ▸ res.2 else tapes l)))) =
          expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun other =>
            expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
              expectation (Multi.rowTapeLaw (P_all) jr) (fun t =>
                f (let res := selectedTapeSwap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
                    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
                    (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                      (fun x _ => row.ready x) x ss_k) pc
                    (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, t)
                  (res.1, fun l => if h : l = jr then h ▸ res.2 else other l))))) := by
        have hstep (table : ↥dom → State) :
            expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes =>
              f (let res := selectedTapeSwap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
                  P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
                  (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                    (fun x _ => row.ready x) x ss_k) pc
                  (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, tapes jr)
                (res.1, fun l => if h : l = jr then h ▸ res.2 else tapes l))) =
            expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun other =>
              expectation (Multi.rowTapeLaw (P_all) jr) (fun t =>
                f (let res := selectedTapeSwap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
                    P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
                    (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                      (fun x _ => row.ready x) x ss_k) pc
                    (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, t)
                  (res.1, fun l => if h : l = jr then h ▸ res.2 else other l)))) := by
          rw [MultiRpl.piLaw_resample m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all)) jr]
          apply congrArg (expectation _); funext other
          apply congrArg (expectation _); funext t
          have hupd : (fun l => if h : l = jr then h ▸ (selectedTapeSwap pivot P.g P.base P.words
              (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
              dom (blockedOf dom cr) (hcover jr)
              (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                (fun x _ => row.ready x) x ss_k) pc
              (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, t)).2
              else if h2 : l = jr then h2 ▸ t else other l) =
              (fun l => if h : l = jr then h ▸ (selectedTapeSwap pivot P.g P.base P.words
              (protocolLayout P) P.tower P.ext P.terminal P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
              dom (blockedOf dom cr) (hcover jr)
              (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                (fun x _ => row.ready x) x ss_k) pc
              (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, t)).2
              else other l) := by
            funext l; by_cases h : l = jr <;> simp [h]
          dsimp only
          simp only [dif_pos rfl]
          exact congrArg f (Prod.ext rfl hupd)
        simp only [hstep]
        exact expectation_comm (FiniteLaw.uniformLaw (↥dom → State)) _ _
      have hR : expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
          expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun tapes =>
            f (table, tapes))) =
          expectation (Multi.piLaw m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all))) (fun other =>
            expectation (FiniteLaw.uniformLaw (↥dom → State)) (fun table =>
              expectation (Multi.rowTapeLaw (P_all) jr) (fun t =>
                f (table, fun l => if h : l = jr then h ▸ t else other l)))) := by
        have hstep (table : ↥dom → State) :=
          MultiRpl.piLaw_resample m (Multi.TapeFor (P_all)) (Multi.rowTapeLaw (P_all)) jr (fun tapes => f (table, tapes))
        simp only [hstep]
        exact expectation_comm (FiniteLaw.uniformLaw (↥dom → State)) _ _
      rw [hL, hR]
      apply congrArg (expectation _); funext other
      have hmass := selectedTapeSwap_mass pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
        (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss_k) pc
        (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes)
        (fun j H tape => anchorKeep_of_mem_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint dom (hcover jr) outside cr s_k x.pubBytes hxr j H tape)
        (fun w => f (w.1, fun l => if h : l = jr then h ▸ w.2 else other l))
      have seedE : expectation (publicSeedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint) =
          seedExpect pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint := by
        funext probe
        exact expectation_publicSeedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint probe
      rw [expectation_uniform, expectation_uniform]
      simp only [Multi.rowTapeLaw, publicTapeLaw, expectation_tapeLaw]
      dsimp only [P, row, jr] at seedE hmass ⊢
      simp only [seedE]
      convert hmass
    · simp only [hxr, ite_false]

theorem fiberRowSwap_fiber
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (M : Nat) (ct : CleanTrace) (pc : PC50) (cr : CleanRec)
    (z : (↥dom → State) × (∀ j, Multi.TapeFor (P_all) j)) :
    runCleanCap M (extendTable dom outside (fiberRowSwap rows fallback dom outside hcover pc cr z).1) ct OracleState.empty = cr ↔
    runCleanCap M (extendTable dom outside z.1) ct OracleState.empty = cr := by
  dsimp only [fiberRowSwap]
  cases hinfo : cr.callKInfo with
  | none => exact Iff.rfl
  | some info =>
    rcases info with ⟨x, ss_k, s_k, dig_k⟩
    by_cases hxr : x.pubBytes ∈ cr.reads
    · simp only [hxr, ite_true]
      let jr := Multi.lookup rows fallback x
      let row := rows jr
      let P := P_all jr
      apply runCleanCap_fiber_iff dom outside M ct OracleState.empty cr _ z.1
      intro q hqb
      dsimp only [selectedTapeSwap, choiceTapeSwap]
      cases selectedIndex pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss_k) pc
          (effective s_k.patches (extendTable dom outside z.1) x.pubBytes) (z.2 jr) with
      | none => rfl
      | some j =>
        exact fixedAttemptSwap_preserves_reads pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint dom (blockedOf dom cr) (hcover jr) j z.1 (z.2 jr) q hqb
    · simp only [hxr, ite_false]

end FiberSwap
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.fiberRowSwap_mass
#print axioms ManySpend.MultiRpl.HiddenW.fiberRowSwap_fiber
