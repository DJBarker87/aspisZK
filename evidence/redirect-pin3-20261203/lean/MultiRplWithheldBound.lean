import MultiRplWithheldSwap
import RplInstCallKInfoProps
import RplHiddenWTreeDistinct

/-! Pointwise post-swap expectation bound (`cleanHit_postSwap_table_bound`) for a fixed
oracle table `table : ↥dom → State` and clean trace `ct`, split from `MultiRplWithheldCore`
for `-M5000` headroom (does not import `MultiRplHiddenW*`). -/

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
open ManySpend.FiniteTree ManySpend.TraceFold ManySpend.SimFresh
open AspisRR.RealSimSplit AspisRR.RealCoupling AspisRR.RealSwap

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader Finset.univ attemptAddressCarrier

section PostSwapBound
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
variable {pivot : Fin 10 → Bool} {m : Nat}
variable (rows : Fin m → Multi.Row pivot F E) (fallback : Fin m)
variable (serialize : PVSim.Causal.Serializer8)
variable (dom : Finset Bytes) (outside : Bytes → State)
variable (wallet : HonestCall.Law PC50)

local notation "P_all" => MultiTable.protocols rows
local notation "TSeed" => MultiTable.Seed rows

theorem cleanHit_postSwap_table_bound
    (hN : NonceAtom wallet)
    (hcover : ∀ j : Fin m,
      let P := (rows j).protocol
      attemptAddressCarrier pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ⊆ dom)
    (M B_forb : Nat) (ct : CleanTrace) (table : ↥dom → State)
    (hlen : (forbiddenList (runCleanCap M (extendTable dom outside table) ct OracleState.empty)).length ≤ B_forb) :
    let τ : (↥dom → State) → CleanRec := fun t => runCleanCap M (extendTable dom outside t) ct OracleState.empty
    let Φ := fiberRowSwap rows fallback dom outside hcover
    expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk =>
      let z := Φ sk.simCoins (τ table) (table, sk.tapes)
      let cr' := τ z.1
      indicator (∃ x ss_k s_k dig_k,
        cr'.callKInfo = some (x, ss_k, s_k, dig_k) ∧
        let jr := Multi.lookup rows fallback x
        let row := rows jr
        let P := row.protocol
        ∃ j_sel pub replay,
          callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
              (fun x _ => row.ready x) x ss_k)
            sk.simCoins dig_k id (z.2 jr) = .inr (some (j_sel, pub, replay)) ∧
          ∃ q ∈ forbiddenList cr',
            (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches (extendTable dom outside z.1))
              (adapterProgram pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
                P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
                (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                (fun x _ => row.ready x) x ss_k sk.simCoins (z.2 jr) dig_k)).1.2) ∨
            q ∈ progQueryList (effective s_k.patches (extendTable dom outside z.1))
              (readTasks (treeTasks pub)
                (finiteReader (publicTRPositions (decodePublic40 (publicTCReader ((z.2 jr) j_sel).tc)).queries)
                  ((z.2 jr) j_sel).tr)))) ≤
      (B_forb : ℚ) * epsPProved +
      ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := by
  intro τ Φ
  set cr := τ table
  cases hinfo : cr.callKInfo with
  | none =>
    have hzero : ∀ sk : TSeed,
        let z := Φ sk.simCoins cr (table, sk.tapes)
        let cr' := τ z.1
        indicator (∃ x ss_k s_k dig_k,
          cr'.callKInfo = some (x, ss_k, s_k, dig_k) ∧
          let jr := Multi.lookup rows fallback x
          let row := rows jr
          let P := row.protocol
          ∃ j_sel pub replay,
            callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
              P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
              (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                (fun x _ => row.ready x) x ss_k)
              sk.simCoins dig_k id (z.2 jr) = .inr (some (j_sel, pub, replay)) ∧
            ∃ q ∈ forbiddenList cr',
              (∃ a, (q, a) ∈ (evalProgram (effective s_k.patches (extendTable dom outside z.1))
                (adapterProgram pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
                  P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
                  (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
                  (fun x _ => row.ready x) x ss_k sk.simCoins (z.2 jr) dig_k)).1.2) ∨
              q ∈ progQueryList (effective s_k.patches (extendTable dom outside z.1))
                (readTasks (treeTasks pub)
                  (finiteReader (publicTRPositions (decodePublic40 (publicTCReader ((z.2 jr) j_sel).tc)).queries)
                    ((z.2 jr) j_sel).tr))) = 0 := by
      intro sk
      have hΦ : Φ sk.simCoins cr (table, sk.tapes) = (table, sk.tapes) := by
        dsimp only [Φ, fiberRowSwap]; rw [hinfo]
      dsimp only; rw [hΦ]
      apply if_neg
      rintro ⟨x, ss_k, s_k, dig_k, hi, _⟩
      rw [hinfo] at hi; cases hi
    simp_rw [hzero]
    rw [expectation_const]
    have heps : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
    positivity
  | some info =>
    rcases info with ⟨x, ss_k, s_k, dig_k⟩
    let jr := Multi.lookup rows fallback x
    let row := rows jr
    let P := row.protocol
    obtain ⟨hpatch_or, hx_read, hdig⟩ := runCleanCap_callKInfo_props' M (extendTable dom outside table)
      ct OracleState.empty [] (fun _ hm => by simp [OracleState.empty] at hm) hinfo
    have hpatch : ∀ e ∈ s_k.patches, e.1 ∈ cr.patched := fun e he => by
      rcases hpatch_or e he with h1 | h2
      · simp at h1
      · exact h2
    have hpt : ∀ sk : TSeed,
        let z := Φ sk.simCoins cr (table, sk.tapes)
        let cr' := τ z.1
        indicator (∃ x' ss_k' s_k' dig_k',
          cr'.callKInfo = some (x', ss_k', s_k', dig_k') ∧
          let jr' := Multi.lookup rows fallback x'
          let row' := rows jr'
          let P' := row'.protocol
          ∃ j_sel pub replay,
            callDraw pivot P'.g P'.base P'.words (protocolLayout P') P'.tower P'.ext P'.terminal
              P'.queryPoint P'.foldPoint P'.earlyGuard P'.traceGuard P'.guard4
              (adapterView (fun _ => sourceVariant P' row'.aw row'.ae ⟨row'.witness, row'.publicInput, row'.wallet⟩)
                (fun x _ => row'.ready x) x' ss_k')
              sk.simCoins dig_k' id (z.2 jr') = .inr (some (j_sel, pub, replay)) ∧
            ∃ q ∈ forbiddenList cr',
              (∃ a, (q, a) ∈ (evalProgram (effective s_k'.patches (extendTable dom outside z.1))
                (adapterProgram pivot P'.g P'.base P'.words (protocolLayout P') P'.tower P'.ext P'.terminal
                  P'.queryPoint P'.foldPoint P'.earlyGuard P'.traceGuard P'.guard4 serialize
                  (fun _ => sourceVariant P' row'.aw row'.ae ⟨row'.witness, row'.publicInput, row'.wallet⟩)
                  (fun x _ => row'.ready x) x' ss_k' sk.simCoins (z.2 jr') dig_k')).1.2) ∨
              q ∈ progQueryList (effective s_k'.patches (extendTable dom outside z.1))
                (readTasks (treeTasks pub)
                  (finiteReader (publicTRPositions (decodePublic40 (publicTCReader ((z.2 jr') j_sel).tc)).queries)
                    ((z.2 jr') j_sel).tr))) ≤
        indicator (∃ j : Fin PTOP.CallLawPivot.K,
          let tc := publicTCReader ((sk.tapes jr) j).tc
          let qs := (decodePublic40 tc).queries
          let old := finiteReader (publicTRPositions qs) ((sk.tapes jr) j).tr
          let pub := pubOf50 P.g (canonicalRep22 P.base P.words P.tower) P.ext qs old
            (seedFieldsFull pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint ((sk.tapes jr) j).tc ((sk.tapes jr) j).fields)
          ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup) +
        indicator (∃ j pub replay,
          callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
            (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
              (fun x _ => row.ready x) x ss_k)
            sk.simCoins dig_k id (sk.tapes jr) = .inr (some (j, pub, replay)) ∧
          let tc := publicTCReader ((sk.tapes jr) j).tc
          let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) ((sk.tapes jr) j).tr
          ∃ a ∈ (transcriptLogX x pub tc ++
                 headReadsX x (sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩) dig_k (publicCoins sk.simCoins j.val).1 old ++
                 topPatches old).map Prod.fst ++
                (treeTasks pub).map (fun t => t.address old),
            a ∈ forbiddenList cr) := by
      intro sk
      dsimp only
      refine le_trans (Core.ind_mono ?_) (Core.ind_or_le _ _)
      intro hhit_post
      let res := selectedTapeSwap pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 dom (blockedOf dom cr) (hcover jr)
        (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
          (fun x _ => row.ready x) x ss_k) sk.simCoins
        (fun H' => effective s_k.patches (extendTable dom outside H') x.pubBytes) (table, sk.tapes jr)
      have hΦ_eq : Φ sk.simCoins cr (table, sk.tapes) =
          (res.1, fun l => if h : l = jr then h ▸ res.2 else sk.tapes l) := by
        dsimp only [Φ, fiberRowSwap]; rw [hinfo]; exact if_pos hx_read
      have hτ_post : τ res.1 = cr := by
        have hf := fiberRowSwap_fiber rows fallback dom outside hcover M ct sk.simCoins cr (table, sk.tapes)
        have hΦ_eq' : fiberRowSwap rows fallback dom outside hcover sk.simCoins cr (table, sk.tapes) =
            (res.1, fun l => if h : l = jr then h ▸ res.2 else sk.tapes l) := hΦ_eq
        rw [hΦ_eq'] at hf
        exact hf.mpr rfl
      rw [hΦ_eq] at hhit_post
      rcases hhit_post with ⟨x', ss_k', s_k', dig_k', hinfo', j_sel, pub', replay', hdraw', hq'⟩
      rw [hτ_post] at hinfo' hq'
      rw [hinfo, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at hinfo'
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hinfo'
      have hres2 : (if h : Multi.lookup rows fallback x = jr then h ▸ res.2 else sk.tapes (Multi.lookup rows fallback x)) = res.2 := dif_pos rfl
      simp only [Prod.fst, Prod.snd] at hdraw' hq'
      rw [hres2] at hdraw' hq'
      exact selectedTapeSwap_hit_implies_bad pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
        P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 serialize
        (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        (fun x => row.ready x) dom (hcover jr) outside cr
        x ss_k s_k dig_k hinfo hpatch hx_read sk.simCoins table (sk.tapes jr) hdig j_sel pub' replay' hdraw' hq'
    have hnodup := treeTasks_nodup_seedLaw_bound pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint wallet
    have hfresh := rpl_patch_and_tasks_fresh pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
      P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4 wallet hN
      (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
        (fun x _ => row.ready x) x ss_k) dig_k (forbiddenList cr)
    have heps : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
    have hlen_q : ((forbiddenList cr).length : ℚ) ≤ (B_forb : ℚ) := by exact_mod_cast hlen
    let f1 : Multi.LocalSeed (P_all) jr → ℚ := fun sj =>
      indicator (∃ j : Fin PTOP.CallLawPivot.K,
        let tc := publicTCReader (sj.publicTape j).tc
        let qs := (decodePublic40 tc).queries
        let old := finiteReader (publicTRPositions qs) (sj.publicTape j).tr
        let pub := pubOf50 P.g (canonicalRep22 P.base P.words P.tower) P.ext qs old
          (seedFieldsFull pivot P.g P.base P.words P.tower P.ext P.terminal P.queryPoint P.foldPoint (sj.publicTape j).tc (sj.publicTape j).fields)
        ¬ ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup)
    let f2 : Multi.LocalSeed (P_all) jr → ℚ := fun sj =>
      indicator (∃ j pub replay,
        callDraw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
          P.queryPoint P.foldPoint P.earlyGuard P.traceGuard P.guard4
          (adapterView (fun _ => sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩)
            (fun x _ => row.ready x) x ss_k)
          sj.simCoins dig_k id sj.publicTape = .inr (some (j, pub, replay)) ∧
        let tc := publicTCReader (sj.publicTape j).tc
        let old := finiteReader (publicTRPositions (decodePublic40 tc).queries) (sj.publicTape j).tr
        ∃ a ∈ (transcriptLogX x pub tc ++
               headReadsX x (sourceVariant P row.aw row.ae ⟨row.witness, row.publicInput, row.wallet⟩) dig_k (publicCoins sj.simCoins j.val).1 old ++
               topPatches old).map Prod.fst ++
              (treeTasks pub).map (fun t => t.address old),
          a ∈ forbiddenList cr)
    have hc1 := Multi.tableSeedLaw_coordinate (P_all) wallet jr f1
    have hc2 := Multi.tableSeedLaw_coordinate (P_all) wallet jr f2
    calc expectation (Multi.tableSeedLaw (P_all) wallet) _
        ≤ expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk => f1 (Multi.projectSeed (P_all) jr sk) + f2 (Multi.projectSeed (P_all) jr sk)) :=
          expectation_mono _ _ _ hpt
      _ = expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk => f1 (Multi.projectSeed (P_all) jr sk)) +
          expectation (Multi.tableSeedLaw (P_all) wallet) (fun sk => f2 (Multi.projectSeed (P_all) jr sk)) :=
          ManySpend.FiniteLaw.expectation_add _ _ _
      _ = expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint wallet) f1 +
          expectation (PublicCampaign.seedLaw pivot P.g P.base P.words (protocolLayout P) P.tower P.ext P.terminal
            P.queryPoint P.foldPoint wallet) f2 := by
          exact congrArg₂ (· + ·) hc1 hc2
      _ ≤ ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) +
          ((forbiddenList cr).length : ℚ) * epsPProved := add_le_add hnodup hfresh
      _ ≤ ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) +
          (B_forb : ℚ) * epsPProved :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hlen_q heps)
      _ = (B_forb : ℚ) * epsPProved +
          ((8 * 1188 * 1188 : Nat) : ℚ) / (Fintype.card State : ℚ) := add_comm _ _

end PostSwapBound
end ManySpend.MultiRpl.HiddenW
end
#print axioms ManySpend.MultiRpl.HiddenW.cleanHit_postSwap_table_bound
