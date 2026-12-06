import RplB4Defs
import RplB4StaleBound

/-! Final adaptive `EarlierBelowRootPatchBoundD` under `lawInd` WITHOUT `hSlotFresh`:
- `lawInd_level0_stale_bound`: bounds level-0 staleness (`LeafPriorHit ∨ LeafSelfColl`) under
  `lawInd` via `lawInd_selected`, `simFresh_raw`, and `seedLaw_coord_coll_le`.
- `lawInd_slotStale_bound`: combines `lawInd_level0_stale_bound` with height induction
  (`uniformLaw_slotStale_le`) to bound `SlotStale` by
  `(Nr + calls * P) * epsPProved + 1122 * ((Nr + calls * P + 1122) / 2^256)`.
- `lawInd_offStale_nodeHit_bound`: lifts `uniformLaw_offStale_nodeHit_le` to `lawInd`.
- `earlier_below_root_patch_boundD_adaptive_lawInd`: proves `EarlierBelowRootPatchBoundD` at
  `B4Prime calls Nr P` with NO `hSlotFresh`.
- `B4Prime_at_target_bounds`: verified numeric value of `B4Prime (2^20) (2^41) 120` in units
  of `2^-100` (`2.980402769... × 10^-8`). -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.Rpl.B4
open HonestCall HonestCall.Rev2
open V1Close
open PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P
open PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P PTOP.ComposeObligations26P
open PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX
open PTOP.AspisPrivacyCertificate55fP PTOP.Weighted55P PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.FiniteLaw ManySpend.SimFresh
open scoped BigOperators

section AdaptiveB4
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Level-0 staleness bound under `lawInd` for a single call `owner : Fin calls`:
- prior reads (`≤ Nr`) + earlier patches (`≤ calls * P`), depending on `(table, real, simRest)`
  (everything except `sim owner`), hit a leaf address with probability `≤ (Nr + calls * P) * epsPProved`;
- distinct leaf slots of call `owner` collide with probability `≤ 66 * ((Nr + calls * P + 1122) / 2^256)`. -/
theorem lawInd_level0_stale_bound
    (D : Finset Bytes) (calls Nr P : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (owner : Fin calls)
    (slotSys : (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      CallSlotSystem D)
    (viewOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → PublicView)
    (digOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → State)
    (priorReadsOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (earlierPatchesOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (hPriorLen : ∀ table real simRest, (priorReadsOf table real simRest).length ≤ Nr)
    (hPatchLen : ∀ table real simRest, (earlierPatchesOf table real simRest).length ≤ calls * P)
    (hPriorCausal : ∀ table real simRest seed,
      (slotSys real (replaceSeed simRest owner seed)).priorReads table = priorReadsOf table real simRest ∧
      (slotSys real (replaceSeed simRest owner seed)).earlierPatches table = earlierPatchesOf table real simRest)
    (hLeafInReads : ∀ table real simRest seed,
      LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (viewOf table real simRest) seed.simCoins (digOf table real simRest) id seed.publicTape),
        z.1 ∈ priorReadsOf table real simRest ++ earlierPatchesOf table real simRest)
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ table real simRest seed,
      LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.publicTape j).tc p₁ ≠ leafCoord (seed.publicTape j).tc p₂ ∧
        (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₁) =
        (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₂)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun real =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun sim =>
          indicator (LevelStale (slotSys real sim) table 0)))) ≤
      (Nr + calls * P : ℚ) * epsPProved +
      (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let TL := tapeLaw SL calls
  have hbound : ∀ (table : ↥D → State)
      (real simRest : Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint),
      expectation SL (fun seed => indicator (LevelStale (slotSys real (replaceSeed simRest owner seed)) table 0)) ≤
      (Nr + calls * P : ℚ) * epsPProved +
      (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
    intro table real simRest
    let R := priorReadsOf table real simRest ++ earlierPatchesOf table real simRest
    have hRlen : (R.length : ℚ) ≤ (Nr + calls * P : ℚ) := by
      have hnat : R.length ≤ Nr + calls * P := by
        simp only [R, List.length_append]
        exact Nat.add_le_add (hPriorLen table real simRest) (hPatchLen table real simRest)
      exact_mod_cast hnat
    have heps_nn : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
    have hprior : SL.mass (fun seed => LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0) ≤
        (Nr + calls * P : ℚ) * epsPProved := by
      rw [mass_expectation]
      have hpt : ∀ seed,
          indicator (LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0) ≤
          indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 (viewOf table real simRest) seed.simCoins (digOf table real simRest) id seed.publicTape),
            z.1 ∈ R) := by
        intro seed
        by_cases h : LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0
        · rw [ind_true h, ind_true (hLeafInReads table real simRest seed h)]
        · simp only [indicator, h, ite_false]; split_ifs <;> norm_num
      calc expectation SL (fun seed => indicator (LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0))
          ≤ expectation SL (fun seed => indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext
              terminal queryPoint foldPoint earlyGuard traceGuard guard4 (viewOf table real simRest)
              seed.simCoins (digOf table real simRest) id seed.publicTape), z.1 ∈ R)) :=
            ManySpend.FiniteLaw.expectation_mono SL _ _ hpt
        _ ≤ (R.length : ℚ) * epsPProved :=
            simFresh_raw pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 wallet hN (viewOf table real simRest) (digOf table real simRest) R
        _ ≤ (Nr + calls * P : ℚ) * epsPProved :=
            mul_le_mul_of_nonneg_right hRlen heps_nn
    have hself : SL.mass (fun seed => LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) ≤
        (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
      rw [mass_expectation]
      have hpt : ∀ seed,
          indicator (LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) ≤
          indicator (∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
            leafCoord (seed.publicTape j).tc p₁ ≠ leafCoord (seed.publicTape j).tc p₂ ∧
            (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₁) =
            (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₂)) := by
        intro seed
        by_cases h : LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0
        · rw [ind_true h, ind_true (hLeafSelfColl table real simRest seed h)]
        · simp only [indicator, h, ite_false]; split_ifs <;> norm_num
      calc expectation SL (fun seed => indicator (LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0))
          ≤ expectation SL (fun seed => indicator (∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
              leafCoord (seed.publicTape j).tc p₁ ≠ leafCoord (seed.publicTape j).tc p₂ ∧
              (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₁) =
              (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₂))) :=
            ManySpend.FiniteLaw.expectation_mono SL _ _ hpt
        _ ≤ ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) / (2 : ℚ)^256 :=
            seedLaw_coord_coll_le pivot g base words layout tower ext terminal queryPoint foldPoint wallet leafCoord
        _ ≤ (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) :=
            leafSelfColl_le_one_level Nr calls P
    calc expectation SL (fun seed => indicator (LevelStale (slotSys real (replaceSeed simRest owner seed)) table 0))
        = SL.mass (fun seed => LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0 ∨
            LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) :=
          (mass_expectation SL _).symm
      _ ≤ SL.mass (fun seed => LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0) +
          SL.mass (fun seed => LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) :=
          law_mass_or_le SL _ _
      _ ≤ (Nr + calls * P : ℚ) * epsPProved +
          (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) :=
          add_le_add hprior hself
  have hsel : ∀ table real,
      expectation TL (fun sim => indicator (LevelStale (slotSys real sim) table 0)) =
      expectation TL (fun simRest =>
        expectation SL (fun seed => indicator (LevelStale (slotSys real (replaceSeed simRest owner seed)) table 0))) := by
    intro table real
    exact tapeLaw_selected SL calls owner (fun sim => indicator (LevelStale (slotSys real sim) table 0))
  change expectation (uniformLaw (↥D → State)) (fun table =>
      expectation TL (fun real =>
        expectation TL (fun sim => indicator (LevelStale (slotSys real sim) table 0)))) ≤ _
  simp_rw [hsel]
  calc expectation (uniformLaw (↥D → State)) (fun table =>
        expectation TL (fun real =>
          expectation TL (fun simRest =>
            expectation SL (fun seed => indicator (LevelStale (slotSys real (replaceSeed simRest owner seed)) table 0)))))
      ≤ expectation (uniformLaw (↥D → State)) (fun _table =>
          expectation TL (fun _real =>
            expectation TL (fun _simRest =>
              ((Nr + calls * P : ℚ) * epsPProved +
               (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256))))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro simRest
        exact hbound table real simRest
    _ = (Nr + calls * P : ℚ) * epsPProved +
        (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
        simp_rw [ManySpend.FiniteLaw.expectation_const]

private theorem expectation_comm {A B : Type} (LA : Law A) (LB : Law B) (f : A → B → ℚ) :
    expectation LA (fun a => expectation LB (fun b => f a b)) =
    expectation LB (fun b => expectation LA (fun a => f a b)) := by
  have hlist : ∀ (xs : List (A × ℚ)) (ys : List (B × ℚ)),
      listExpect xs (fun a => listExpect ys (fun b => f a b)) =
      listExpect ys (fun b => listExpect xs (fun a => f a b)) := by
    intro xs
    induction xs with
    | nil =>
      intro ys
      induction ys with
      | nil => simp [listExpect]
      | cons y ytl ihy =>
        simp only [listExpect, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, mul_zero, zero_add] at ihy ⊢
        exact ihy
    | cons x xtl ihx =>
      intro ys
      induction ys with
      | nil =>
        have h0 := ihx []
        simp only [listExpect, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, mul_zero, zero_add] at h0 ⊢
        exact h0
      | cons y ytl ihy =>
        have h1 := ihx (y :: ytl)
        have h2 := ihy
        have h3 := ihx ytl
        simp only [listExpect, List.map_cons, List.sum_cons] at h1 h2 h3 ⊢
        linarith
  exact hlist LA.weights LB.weights

private theorem expectation_add {A : Type} (LA : Law A) (f g : A → ℚ) :
    expectation LA (fun a => f a + g a) = expectation LA f + expectation LA g := by
  have hlist : ∀ (xs : List (A × ℚ)),
      listExpect xs (fun a => f a + g a) = listExpect xs f + listExpect xs g := by
    intro xs
    induction xs with
    | nil => simp [listExpect]
    | cons hd tl ih =>
      simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring
  exact hlist LA.weights

/-- Full per-call `SlotStale` bound under `lawInd`:
combines level-0 staleness (`lawInd_level0_stale_bound`) with height induction
(`uniformLaw_slotStale_le`) over levels `1 .. 16`. -/
theorem lawInd_slotStale_bound
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr P : Nat) (defaultState : State)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (owner : Fin calls)
    (slotSys : (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      CallSlotSystem D)
    (hAdaptive : ∀ real sim, AdaptiveSound Nr calls P defaultState (slotSys real sim))
    (viewOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → PublicView)
    (digOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → State)
    (priorReadsOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (earlierPatchesOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (hPriorLen : ∀ table real simRest, (priorReadsOf table real simRest).length ≤ Nr)
    (hPatchLen : ∀ table real simRest, (earlierPatchesOf table real simRest).length ≤ calls * P)
    (hPriorCausal : ∀ table real simRest seed,
      (slotSys real (replaceSeed simRest owner seed)).priorReads table = priorReadsOf table real simRest ∧
      (slotSys real (replaceSeed simRest owner seed)).earlierPatches table = earlierPatchesOf table real simRest)
    (hLeafInReads : ∀ table real simRest seed,
      LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (viewOf table real simRest) seed.simCoins (digOf table real simRest) id seed.publicTape),
        z.1 ∈ priorReadsOf table real simRest ++ earlierPatchesOf table real simRest)
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ table real simRest seed,
      LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.publicTape j).tc p₁ ≠ leafCoord (seed.publicTape j).tc p₂ ∧
        (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₁) =
        (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₂)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun real =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun sim =>
          indicator (SlotStale (slotSys real sim) table)))) ≤
      (Nr + calls * P : ℚ) * epsPProved +
      (internalNodesPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let TL := tapeLaw SL calls
  let U := uniformLaw (↥D → State)
  let cStep : ℚ := (childLevelsPerCall : ℚ) *
    ((pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256))
  have hcomm1 :
      expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        indicator (SlotStale (slotSys real sim) table)))) =
      expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
        indicator (SlotStale (slotSys real sim) table)))) := by
    rw [expectation_comm U TL]
    apply congrArg (expectation TL); funext real
    exact expectation_comm U TL _
  have hcomm0 :
      expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
        indicator (LevelStale (slotSys real sim) table 0)))) =
      expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        indicator (LevelStale (slotSys real sim) table 0)))) := by
    symm
    rw [expectation_comm U TL]
    apply congrArg (expectation TL); funext real
    exact expectation_comm U TL _
  have hstep :
      expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
        indicator (SlotStale (slotSys real sim) table)))) ≤
      expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
        indicator (LevelStale (slotSys real sim) table 0)))) + cStep := by
    calc expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
            indicator (SlotStale (slotSys real sim) table))))
        ≤ expectation TL (fun real => expectation TL (fun sim =>
            expectation U (fun table => indicator (LevelStale (slotSys real sim) table 0)) + cStep)) := by
          apply ManySpend.FiniteLaw.expectation_mono; intro real
          apply ManySpend.FiniteLaw.expectation_mono; intro sim
          exact uniformLaw_slotStale_le hBytesInj (hAdaptive real sim)
      _ = expectation TL (fun real =>
            expectation TL (fun sim => expectation U (fun table =>
              indicator (LevelStale (slotSys real sim) table 0))) + cStep) := by
          apply congrArg (expectation TL); funext real
          rw [expectation_add, ManySpend.FiniteLaw.expectation_const]
      _ = expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
            indicator (LevelStale (slotSys real sim) table 0)))) + cStep := by
          rw [expectation_add, ManySpend.FiniteLaw.expectation_const]
  have h0 := lawInd_level0_stale_bound pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 D calls Nr P rest wallet hN owner slotSys viewOf digOf
    priorReadsOf earlierPatchesOf hPriorLen hPatchLen hPriorCausal hLeafInReads leafCoord hLeafSelfColl
  calc expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          indicator (SlotStale (slotSys real sim) table))))
      = expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
          indicator (SlotStale (slotSys real sim) table)))) := hcomm1
    _ ≤ expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
          indicator (LevelStale (slotSys real sim) table 0)))) + cStep := hstep
    _ = expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          indicator (LevelStale (slotSys real sim) table 0)))) + cStep := by rw [hcomm0]
    _ ≤ ((Nr + calls * P : ℚ) * epsPProved +
         (pathsPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) + cStep :=
        add_le_add h0 (le_refl cStep)
    _ = (Nr + calls * P : ℚ) * epsPProved +
        (internalNodesPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
        simp only [cStep, childLevelsPerCall, pathsPerCall, internalNodesPerCall]
        push_cast; ring

/-- Off-`SlotStale` internal node hit bound lifted to `lawInd`. -/
theorem lawInd_offStale_nodeHit_bound
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr P : Nat) (defaultState : State)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50)
    (slotSys : (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      CallSlotSystem D)
    (hAdaptive : ∀ real sim, AdaptiveSound Nr calls P defaultState (slotSys real sim)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun real =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun sim =>
          indicator (¬ SlotStale (slotSys real sim) table ∧
            ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
              (slotSys real sim).nodeAddrAt defaultState table p h ∈ (slotSys real sim).earlierPatches table)))) ≤
      (internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256) := by
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let TL := tapeLaw SL calls
  let U := uniformLaw (↥D → State)
  have hcomm :
      expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
        indicator (¬ SlotStale (slotSys real sim) table ∧
          ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
            (slotSys real sim).nodeAddrAt defaultState table p h ∈ (slotSys real sim).earlierPatches table)))) =
      expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
        indicator (¬ SlotStale (slotSys real sim) table ∧
          ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
            (slotSys real sim).nodeAddrAt defaultState table p h ∈ (slotSys real sim).earlierPatches table)))) := by
    rw [expectation_comm U TL]
    apply congrArg (expectation TL); funext real
    exact expectation_comm U TL _
  rw [hcomm]
  calc expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
          indicator (¬ SlotStale (slotSys real sim) table ∧
            ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
              (slotSys real sim).nodeAddrAt defaultState table p h ∈ (slotSys real sim).earlierPatches table))))
      ≤ expectation TL (fun _real => expectation TL (fun _sim =>
          ((internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256)))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro sim
        exact uniformLaw_offStale_nodeHit_le hBytesInj (hAdaptive real sim)
    _ = (internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256) := by
        simp [ManySpend.FiniteLaw.expectation_const]

/-- Final adaptive `EarlierBelowRootPatchBoundD` under `lawInd` with NO `hSlotFresh`:
replaces the false pointwise `hSlotFresh` by the `SlotStale` event bounded by height induction. -/
theorem earlier_below_root_patch_boundD_adaptive_lawInd
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr P : Nat) (defaultState : State)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (shownByD : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Prop)
    (installedBy : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → List (Bytes × State × Nat))
    (call : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hCallsBelow : ∀ d owner, shownByD d owner → owner < calls)
    (slotSys : Fin calls →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      CallSlotSystem D)
    (hAdaptive : ∀ owner real sim, AdaptiveSound Nr calls P defaultState (slotSys owner real sim))
    (viewOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → PublicView)
    (digOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → State)
    (priorReadsOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (earlierPatchesOf : Fin calls → (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (hPriorLen : ∀ owner table real simRest, (priorReadsOf owner table real simRest).length ≤ Nr)
    (hPatchLen : ∀ owner table real simRest, (earlierPatchesOf owner table real simRest).length ≤ calls * P)
    (hOwnerCausal : ∀ owner table real simRest seed,
      (slotSys owner real (replaceSeed simRest owner seed)).priorReads table = priorReadsOf owner table real simRest ∧
      (slotSys owner real (replaceSeed simRest owner seed)).earlierPatches table = earlierPatchesOf owner table real simRest ∧
      (LevelPriorHit (slotSys owner real (replaceSeed simRest owner seed)) table 0 →
        ∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 (viewOf owner table real simRest) seed.simCoins
          (digOf owner table real simRest) id seed.publicTape),
          z.1 ∈ priorReadsOf owner table real simRest ++ earlierPatchesOf owner table real simRest))
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ owner table real simRest seed,
      LevelSelfColl (slotSys owner real (replaceSeed simRest owner seed)) table 0 →
      ∃ (j : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.publicTape j).tc p₁ ≠ leafCoord (seed.publicTape j).tc p₂ ∧
        (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₁) =
        (seed.publicTape j).tr (leafCoord (seed.publicTape j).tc p₂))
    (hHitCover : ∀ (owner : Fin calls) table real sim,
      let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real sim
      (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
        LevelPriorHit (slotSys owner real sim) table 0) ∧
      (NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
        ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
          (slotSys owner real sim).nodeAddrAt defaultState table p h ∈
            (slotSys owner real sim).earlierPatches table)) :
    EarlierBelowRootPatchBoundD HonestCall.Draw.oracle
      (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet).mass
      shownByD installedBy rootShape patchesBeforeCall call (B4Prime calls Nr P) := by
  let L := lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet
  let SL := seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet
  let TL := tapeLaw SL calls
  let U := uniformLaw (↥D → State)
  unfold EarlierBelowRootPatchBoundD
  rw [mass_expectation, lawInd_expectation]
  have hpt : ∀ table real sim,
      indicator (EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call
        (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest table real sim)) ≤
      ∑ i : Fin calls,
        (indicator (SlotStale (slotSys i real sim) table) +
         indicator (¬ SlotStale (slotSys i real sim) table ∧
           ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
             (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table)) := by
    intro table real sim
    let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest table real sim
    by_cases hhit : EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call d
    · have hhit_orig := hhit
      obtain ⟨owner, addr, hshown, hinst, hroot, hnot⟩ := hhit
      have hlt : owner < calls := hCallsBelow d owner hshown
      let i : Fin calls := ⟨owner, hlt⟩
      simp only [NoEarlierBelowRootPatch, not_forall] at hnot
      obtain ⟨p, hp, a, ha, hne⟩ := hnot
      have hmem : a ∈ (patchesBeforeCall d owner).map Prod.fst :=
        mem_map_fst_of_findPatch_ne_none _ a hne
      have hterm : (1 : ℚ) ≤
          indicator (SlotStale (slotSys i real sim) table) +
          indicator (¬ SlotStale (slotSys i real sim) table ∧
            ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
              (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table) := by
        by_cases hst : SlotStale (slotSys i real sim) table
        · rw [ind_true hst]
          have hnn := ind_nonneg (¬ SlotStale (slotSys i real sim) table ∧
            ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
              (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table)
          linarith
        · rcases reads_leaf_or_node (call d d.oracle owner addr).oracle p a ha with hleaf | ⟨l, r, hnode⟩
          · have hleafHit : LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d :=
              ⟨addr, hshown, hinst, hroot, p, hp, by rwa [← hleaf]⟩
            have h0 : LevelPriorHit (slotSys i real sim) table 0 := (hHitCover i table real sim).1 hleafHit
            exact absurd ⟨0, Nat.zero_le _, Or.inl h0⟩ hst
          · have hnodeHit : NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call i.val d :=
              ⟨addr, hshown, hinst, hroot, p, hp, l, r, by rwa [← hnode], by rwa [← hnode]⟩
            have hslot := (hHitCover i table real sim).2 hnodeHit
            have h2 : indicator (¬ SlotStale (slotSys i real sim) table ∧
              ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
                (slotSys i real sim).nodeAddrAt defaultState table p h ∈
                  (slotSys i real sim).earlierPatches table) = 1 := ind_true ⟨hst, hslot⟩
            rw [h2]
            have hnn := ind_nonneg (SlotStale (slotSys i real sim) table)
            linarith
      change indicator (EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call d) ≤ _
      rw [ind_true hhit_orig]
      calc (1 : ℚ)
          ≤ indicator (SlotStale (slotSys i real sim) table) +
            indicator (¬ SlotStale (slotSys i real sim) table ∧
              ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
                (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table) := hterm
        _ ≤ ∑ j : Fin calls,
              (indicator (SlotStale (slotSys j real sim) table) +
               indicator (¬ SlotStale (slotSys j real sim) table ∧
                 ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
                   (slotSys j real sim).nodeAddrAt defaultState table p h ∈ (slotSys j real sim).earlierPatches table)) :=
            Finset.single_le_sum
              (fun j _ => add_nonneg (ind_nonneg _) (ind_nonneg _))
              (Finset.mem_univ i)
    · change indicator (EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call d) ≤ _
      simp only [indicator, hhit, ite_false]
      exact Finset.sum_nonneg fun j _ => add_nonneg (ind_nonneg _) (ind_nonneg _)
  have hexp_sum : ∀ {A : Type} (LA : Law A) (f : Fin calls → A → ℚ),
      expectation LA (fun a => ∑ i : Fin calls, f i a) = ∑ i : Fin calls, expectation LA (f i) := by
    intro A LA f
    have hlist : ∀ (xs : List (A × ℚ)),
        listExpect xs (fun a => ∑ i : Fin calls, f i a) = ∑ i : Fin calls, listExpect xs (f i) := by
      intro xs
      induction xs with
      | nil => simp [listExpect]
      | cons hd tl ih =>
        calc listExpect (hd :: tl) (fun a => ∑ i : Fin calls, f i a)
            = hd.2 * (∑ i : Fin calls, f i hd.1) + listExpect tl (fun a => ∑ i : Fin calls, f i a) := rfl
          _ = (∑ i : Fin calls, hd.2 * f i hd.1) + (∑ i : Fin calls, listExpect tl (f i)) := by
              rw [Finset.mul_sum, ih]
          _ = ∑ i : Fin calls, (hd.2 * f i hd.1 + listExpect tl (f i)) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin calls, listExpect (hd :: tl) (f i) := rfl
    exact hlist LA.weights
  calc expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          indicator (EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call
            (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest table real sim)))))
      ≤ expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          ∑ i : Fin calls,
            (indicator (SlotStale (slotSys i real sim) table) +
             indicator (¬ SlotStale (slotSys i real sim) table ∧
               ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
                 (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table))))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro sim
        exact hpt table real sim
    _ = ∑ i : Fin calls,
          (expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
              indicator (SlotStale (slotSys i real sim) table)))) +
           expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
              indicator (¬ SlotStale (slotSys i real sim) table ∧
                ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
                  (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table))))) := by
        simp_rw [hexp_sum TL, hexp_sum U, expectation_add TL, expectation_add U]
    _ ≤ ∑ _i : Fin calls,
          (((Nr + calls * P : ℚ) * epsPProved +
            (internalNodesPerCall : ℚ) * ((Nr + calls * P + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) +
           (internalNodesPerCall : ℚ) * ((calls * P : ℚ) / (2 : ℚ)^256)) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add
          (lawInd_slotStale_bound pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 hBytesInj D calls Nr P defaultState rest wallet hN i
            (slotSys i) (hAdaptive i) (viewOf i) (digOf i) (priorReadsOf i) (earlierPatchesOf i)
            (hPriorLen i) (hPatchLen i)
            (fun table real simRest seed => ⟨(hOwnerCausal i table real simRest seed).1, (hOwnerCausal i table real simRest seed).2.1⟩)
            (fun table real simRest seed => (hOwnerCausal i table real simRest seed).2.2)
            leafCoord (hLeafSelfColl i))
          (lawInd_offStale_nodeHit_bound pivot g base words layout tower ext terminal queryPoint foldPoint
            hBytesInj D calls Nr P defaultState rest wallet (slotSys i) (hAdaptive i))
    _ = B4Prime calls Nr P := by
        simp [B4Prime, Finset.sum_const, nsmul_eq_mul]; ring

end AdaptiveB4

/-- Verified numeric evaluation of `B4Prime` at `calls = 2^20`, `Nr = 2^41`, `P = 120`,
in units of `2^-100`: `2.9804027 × 10^-8 ≤ B4Prime (2^20) (2^41) 120 * 2^100 ≤ 2.9804028 × 10^-8`
(≈ `2^-25.00` in units of `2^-100`, i.e. `B4' ≈ 2^-125.00`). -/
theorem B4Prime_at_target_bounds :
    (29804027 : ℚ) / (10 : ℚ)^15 ≤ B4Prime (2^20) (2^41) 120 * (2 : ℚ)^100 ∧
    B4Prime (2^20) (2^41) 120 * (2 : ℚ)^100 ≤ (29804028 : ℚ) / (10 : ℚ)^15 := by
  rw [B4Prime_eq]
  constructor <;> norm_num

#print axioms SlotStale_iff
#print axioms uniformLaw_fresh_node_hit_cond_le
#print axioms uniformLaw_slotStale_le
#print axioms uniformLaw_offStale_nodeHit_le
#print axioms seedLaw_coord_coll_le
#print axioms lawInd_slotStale_bound
#print axioms earlier_below_root_patch_boundD_adaptive_lawInd
#print axioms B4Prime_at_target_bounds

end ManySpend.Rpl.B4
