import RplB4Defs
import RplB4StaleBound
import MultiLaw

/-! Table-provider adaptive `EarlierBelowRootPatchBoundD` under `MultiRpl.lawInd`
WITHOUT `hSlotFresh` and with ZERO `m`-dependence in `B4Prime calls Nr P`:
- For each call `owner : Fin calls`, the call's row `j := rowOf owner table real simRest : Fin m`
  is chosen adaptively from the prefix `(table, real, simRest)` outside `sim owner`.
- `lawInd_level0_stale_bound`: factors `Multi.tableSeedLaw P wallet` at row `j` via
  `MultiRpl.tableSeedLaw_embed_expectation`, then applies single-row `simFresh_raw` and
  `seedLaw_coord_coll_le` at `P j`. Since `j` is fixed by `(table, real, simRest)`, there is
  NO union bound over `Fin m`: the bound is independent of `m`.
- `lawInd_slotStale_bound` and `lawInd_offStale_nodeHit_bound`: lift `uniformLaw_slotStale_le`
  and `uniformLaw_offStale_nodeHit_le` directly to `MultiRpl.lawInd`.
- `earlier_below_root_patch_boundD_guarded_lawInd` and `_rowDispatch`: prove
  `EarlierBelowRootPatchBoundD` at `B4Prime calls Nr P` (exact same constant as single-row,
  zero `m`-dependence when `P = 120`). -/

noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace ManySpend.MultiRpl.B4.Guarded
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
open ManySpend.Rpl.B4
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.FiniteLaw ManySpend.SimFresh
open scoped BigOperators

private theorem expectation_comm' {A B : Type} (LA : Law A) (LB : Law B) (f : A → B → ℚ) :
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

private theorem piLaw_resample : ∀ (m : Nat) (T : Fin m → Type) (draws : ∀ i, Law (T i))
    (i : Fin m) (test : (∀ k, T k) → ℚ),
    expectation (Multi.piLaw m T draws) test =
      expectation (Multi.piLaw m T draws) (fun other =>
        expectation (draws i) (fun t =>
          test (fun k => if h : k = i then h ▸ t else other k))) := by
  intro m
  induction m with
  | zero => intro T draws i; exact Fin.elim0 i
  | succ m ih =>
    intro T draws i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro test
      simp only [Multi.piLaw, expectation_bind, expectation_push]
      have hupd (head : T 0) (tail : ∀ k : Fin m, T k.succ) (t : T 0) :
          (fun k : Fin (m + 1) => if h : k = 0 then h ▸ t else Fin.cases head tail k) =
            Fin.cases t tail := by
        funext k
        refine Fin.cases ?_ (fun j => ?_) k
        · simp
        · simp [Fin.succ_ne_zero]
      simp only [hupd, expectation_const]
      exact expectation_comm' (draws 0) (Multi.piLaw m (fun k => T k.succ) (fun k => draws k.succ))
        (fun t tail => test (Fin.cases t tail))
    · intro test
      simp only [Multi.piLaw, expectation_bind, expectation_push]
      apply congrArg (expectation (draws 0))
      funext head
      have hupd (tail : ∀ k : Fin m, T k.succ) (t : T j.succ) :
          (fun k : Fin (m + 1) => if h : k = j.succ then h ▸ t else Fin.cases head tail k) =
            Fin.cases head (fun k : Fin m => if h : k = j then h ▸ t else tail k) := by
        funext k
        refine Fin.cases ?_ (fun l => ?_) k
        · simp [(Fin.succ_ne_zero j).symm]
        · by_cases h : l = j
          · subst h; simp
          · have h' : l.succ ≠ j.succ := fun eq => h (Fin.succ_injective _ eq)
            simp [h, h']
      simp only [hupd]
      exact ih (fun k => T k.succ) (fun k => draws k.succ) j (fun tail => test (Fin.cases head tail))

/-- Seed type alias matching `ManySpend.MultiRpl.Seed` (`rfl`). -/
abbrev Seed {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E) := Multi.TableSeed P

/-- Embed a single-row seed into a table seed, matching `ManySpend.MultiRpl.embedSeed` (`rfl`). -/
def embedSeed {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (j : Fin m) (other : ∀ k, Multi.TapeFor P k) (s' : Multi.LocalSeed P j) : Seed P where
  realCoins := s'.realCoins
  simCoins := s'.simCoins
  tapes := fun k => if h : k = j then h ▸ s'.publicTape else other k

theorem tableSeedLaw_embed_expectation {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (wallet : Law PC50) (j : Fin m) (test : Seed P → ℚ) :
    expectation (Multi.tableSeedLaw P wallet) test =
      expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
        expectation (PublicCampaign.seedLaw pivot (P j).g (P j).base (P j).words
          (protocolLayout (P j)) (P j).tower (P j).ext (P j).terminal
          (P j).queryPoint (P j).foldPoint wallet) (fun sj =>
            test (embedSeed P j other sj))) := by
  simp only [Multi.tableSeedLaw, PublicCampaign.seedLaw, expectation_bind, expectation_push]
  have hinner (real : PC50) :
      expectation wallet (fun sim =>
        expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
          test ⟨real, sim, tapes⟩)) =
      expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
        expectation wallet (fun sim =>
          expectation (Multi.rowTapeLaw P j) (fun t =>
            test (embedSeed P j other ⟨real, sim, t⟩)))) := by
    have hstep (sim : PC50) :
        expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun tapes =>
          test ⟨real, sim, tapes⟩) =
        expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
          expectation (Multi.rowTapeLaw P j) (fun t =>
            test (embedSeed P j other ⟨real, sim, t⟩))) :=
      piLaw_resample m (Multi.TapeFor P) (Multi.rowTapeLaw P) j (fun tapes => test ⟨real, sim, tapes⟩)
    simp only [hstep]
    exact expectation_comm' wallet (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) _
  simp only [hinner]
  rw [expectation_comm' wallet (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P))]
  rfl

/-- Decoupled draw, definitionally equal (`rfl`) to `ManySpend.MultiRpl.drawOfInd`. -/
def drawOfInd {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P)
    (table : ↥D → State) (real sim : Fin n → Seed P) :
    HonestCall.Draw Unit Bytes State (Seed P) :=
  { MultiCampaign.drawOf P D n rest table real with
    simSamplerCoins := MultiCampaign.seedAt P rest.tailSeed sim
    simCodeCoins := MultiCampaign.seedAt P rest.tailSeed sim }

/-- Decoupled table campaign law, definitionally equal (`rfl`) to `ManySpend.MultiRpl.lawInd`. -/
def lawInd {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50) :
    Law (HonestCall.Draw Unit Bytes State (Seed P)) :=
  bind (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
    bind (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun real =>
      push (tapeLaw (Multi.tableSeedLaw P wallet) n) (drawOfInd P D n rest table real)))

theorem lawInd_expectation {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)
    (D : Finset Bytes) (n : Nat) (rest : MultiCampaign.Rest P) (wallet : Law PC50)
    (test : HonestCall.Draw Unit Bytes State (Seed P) → ℚ) :
    expectation (lawInd P D n rest wallet) test =
      expectation (FiniteLaw.uniformLaw (↥D → State)) (fun table =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun real =>
          expectation (tapeLaw (Multi.tableSeedLaw P wallet) n) (fun sim =>
            test (drawOfInd P D n rest table real sim)))) := by
  simp only [lawInd, expectation_bind, expectation_push]

/-- Build an adaptive per-call slot system from a row-indexed family `slotSysRow`
and a row selector `rowAt` (where `rowAt table` is determined by the prefix before the call). -/
def dispatchSlotSys {D : Finset Bytes} {m : Nat}
    (slotSysRow : Fin m → CallSlotSystem D)
    (rowAt : (↥D → State) → Fin m) : CallSlotSystem D where
  priorReads table := (slotSysRow (rowAt table)).priorReads table
  earlierPatches table := (slotSysRow (rowAt table)).earlierPatches table
  slotId table := (slotSysRow (rowAt table)).slotId table
  childAddr table := (slotSysRow (rowAt table)).childAddr table
  sib table := (slotSysRow (rowAt table)).sib table
  side table := (slotSysRow (rowAt table)).side table

section AdaptiveB4Table
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    {pivot : Fin 10 → Bool} {m : Nat}
    (P : Fin m → PublicProtocol pivot F E)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Level-0 staleness bound under `MultiRpl.lawInd` for a single call `owner : Fin calls`
whose row `j := rowOf table real simRest` is determined by `(table, real, simRest)` outside
`sim owner`. Zero `m`-dependence: factors `Multi.tableSeedLaw` at the single row `j`. -/
theorem lawInd_level0_stale_bound
    (D : Finset Bytes) (calls Nr Pcap : Nat)
    (rest : MultiCampaign.Rest P)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (owner : Fin calls)
    (slotSys : (Fin calls → Seed P) → (Fin calls → Seed P) → CallSlotSystem D)
    (rowOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → Fin m)
    (viewOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → PublicView)
    (digOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → State)
    (priorReadsOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (earlierPatchesOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (hPriorLen : ∀ table real simRest, (priorReadsOf table real simRest).length ≤ Nr)
    (hPatchLen : ∀ table real simRest, (earlierPatchesOf table real simRest).length ≤ calls * Pcap)
    (hPriorCausal : ∀ table real simRest seed,
      (slotSys real (replaceSeed simRest owner seed)).priorReads table = priorReadsOf table real simRest ∧
      (slotSys real (replaceSeed simRest owner seed)).earlierPatches table = earlierPatchesOf table real simRest)
    (hLeafInReads : ∀ table real simRest seed,
      let j := rowOf table real simRest
      let Pj := P j
      LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
        Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
        (viewOf table real simRest) seed.simCoins (digOf table real simRest) id (seed.tapes j)),
        z.1 ∈ priorReadsOf table real simRest ++ earlierPatchesOf table real simRest)
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ table real simRest seed,
      let j := rowOf table real simRest
      LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.tapes j k).tc p₁ ≠ leafCoord (seed.tapes j k).tc p₂ ∧
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₁) =
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₂)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun real =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun sim =>
          indicator (LevelStale (slotSys real sim) table 0)))) ≤
      (Nr + calls * Pcap : ℚ) * epsPProved +
      (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
  let SL := Multi.tableSeedLaw P wallet
  let TL := tapeLaw SL calls
  have hbound : ∀ (table : ↥D → State) (real simRest : Fin calls → Seed P),
      expectation SL (fun seed => indicator (LevelStale (slotSys real (replaceSeed simRest owner seed)) table 0)) ≤
      (Nr + calls * Pcap : ℚ) * epsPProved +
      (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
    intro table real simRest
    let j := rowOf table real simRest
    let Pj := P j
    let SLj := PublicCampaign.seedLaw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
      Pj.terminal Pj.queryPoint Pj.foldPoint wallet
    let R := priorReadsOf table real simRest ++ earlierPatchesOf table real simRest
    have hRlen : (R.length : ℚ) ≤ (Nr + calls * Pcap : ℚ) := by
      have hnat : R.length ≤ Nr + calls * Pcap := by
        simp only [R, List.length_append]
        exact Nat.add_le_add (hPriorLen table real simRest) (hPatchLen table real simRest)
      exact_mod_cast hnat
    have heps_nn : (0 : ℚ) ≤ epsPProved := by rw [epsPProved_eq]; positivity
    have hprior : SL.mass (fun seed => LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0) ≤
        (Nr + calls * Pcap : ℚ) * epsPProved := by
      rw [mass_expectation, tableSeedLaw_embed_expectation P wallet j]
      calc expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
            expectation SLj (fun sj =>
              indicator (LevelPriorHit (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0)))
          ≤ expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun _other =>
              (Nr + calls * Pcap : ℚ) * epsPProved) := by
            apply ManySpend.FiniteLaw.expectation_mono
            intro other
            have hpt : ∀ sj : Multi.LocalSeed P j,
                indicator (LevelPriorHit (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0) ≤
                indicator (∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
                  Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
                  (viewOf table real simRest) sj.simCoins (digOf table real simRest) id sj.publicTape),
                  z.1 ∈ R) := by
              intro sj
              by_cases h : LevelPriorHit (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0
              · have h1 := hLeafInReads table real simRest (embedSeed P j other sj) h
                have hsim : (embedSeed P j other sj).simCoins = sj.simCoins := rfl
                have htape : (embedSeed P j other sj).tapes j = sj.publicTape := by
                  simp [embedSeed]
                rw [hsim, htape] at h1
                rw [ind_true h, ind_true h1]
              · simp only [indicator, h, ite_false]; split_ifs <;> norm_num
            calc expectation SLj (fun sj =>
                  indicator (LevelPriorHit (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0))
                ≤ expectation SLj (fun sj =>
                    indicator (∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
                      Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
                      (viewOf table real simRest) sj.simCoins (digOf table real simRest) id sj.publicTape),
                      z.1 ∈ R)) :=
                  ManySpend.FiniteLaw.expectation_mono SLj _ _ hpt
              _ ≤ (R.length : ℚ) * epsPProved :=
                  simFresh_raw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
                    Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
                    wallet hN (viewOf table real simRest) (digOf table real simRest) R
              _ ≤ (Nr + calls * Pcap : ℚ) * epsPProved :=
                  mul_le_mul_of_nonneg_right hRlen heps_nn
        _ = (Nr + calls * Pcap : ℚ) * epsPProved :=
            ManySpend.FiniteLaw.expectation_const _ _
    have hself : SL.mass (fun seed => LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) ≤
        (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
      rw [mass_expectation, tableSeedLaw_embed_expectation P wallet j]
      calc expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun other =>
            expectation SLj (fun sj =>
              indicator (LevelSelfColl (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0)))
          ≤ expectation (Multi.piLaw m (Multi.TapeFor P) (Multi.rowTapeLaw P)) (fun _other =>
              (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) := by
            apply ManySpend.FiniteLaw.expectation_mono
            intro other
            have hpt : ∀ sj : Multi.LocalSeed P j,
                indicator (LevelSelfColl (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0) ≤
                indicator (∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
                  leafCoord (sj.publicTape k).tc p₁ ≠ leafCoord (sj.publicTape k).tc p₂ ∧
                  (sj.publicTape k).tr (leafCoord (sj.publicTape k).tc p₁) =
                  (sj.publicTape k).tr (leafCoord (sj.publicTape k).tc p₂)) := by
              intro sj
              by_cases h : LevelSelfColl (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0
              · have h1 := hLeafSelfColl table real simRest (embedSeed P j other sj) h
                have htape : (embedSeed P j other sj).tapes j = sj.publicTape := by
                  simp [embedSeed]
                rw [htape] at h1
                rw [ind_true h, ind_true h1]
              · simp only [indicator, h, ite_false]; split_ifs <;> norm_num
            calc expectation SLj (fun sj =>
                  indicator (LevelSelfColl (slotSys real (replaceSeed simRest owner (embedSeed P j other sj))) table 0))
                ≤ expectation SLj (fun sj =>
                    indicator (∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
                      leafCoord (sj.publicTape k).tc p₁ ≠ leafCoord (sj.publicTape k).tc p₂ ∧
                      (sj.publicTape k).tr (leafCoord (sj.publicTape k).tc p₁) =
                      (sj.publicTape k).tr (leafCoord (sj.publicTape k).tc p₂))) :=
                  ManySpend.FiniteLaw.expectation_mono SLj _ _ hpt
              _ ≤ ((PTOP.CallLawPivot.K * pathsPerCall * pathsPerCall : Nat) : ℚ) / (2 : ℚ)^256 :=
                  seedLaw_coord_coll_le pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
                    Pj.terminal Pj.queryPoint Pj.foldPoint wallet leafCoord
              _ ≤ (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) :=
                  leafSelfColl_le_one_level Nr calls Pcap
        _ = (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) :=
            ManySpend.FiniteLaw.expectation_const _ _
    calc expectation SL (fun seed => indicator (LevelStale (slotSys real (replaceSeed simRest owner seed)) table 0))
        = SL.mass (fun seed => LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0 ∨
            LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) :=
          (mass_expectation SL _).symm
      _ ≤ SL.mass (fun seed => LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0) +
          SL.mass (fun seed => LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0) :=
          law_mass_or_le SL _ _
      _ ≤ (Nr + calls * Pcap : ℚ) * epsPProved +
          (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) :=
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
              ((Nr + calls * Pcap : ℚ) * epsPProved +
               (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256))))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro table
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro simRest
        exact hbound table real simRest
    _ = (Nr + calls * Pcap : ℚ) * epsPProved +
        (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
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

/-- Full per-call `SlotStale` bound under `MultiRpl.lawInd`:
combines level-0 staleness (`lawInd_level0_stale_bound`) with height induction
(`uniformLaw_slotStale_le`) over levels `1 .. 16`. -/
theorem lawInd_slotStale_bound
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr Pcap : Nat) (defaultState : State)
    (rest : MultiCampaign.Rest P)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (owner : Fin calls)
    (slotSys : (Fin calls → Seed P) → (Fin calls → Seed P) → CallSlotSystem D)
    (hAdaptive : ∀ real sim, AdaptiveSound Nr calls Pcap defaultState (slotSys real sim))
    (rowOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → Fin m)
    (viewOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → PublicView)
    (digOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → State)
    (priorReadsOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (earlierPatchesOf : (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (hPriorLen : ∀ table real simRest, (priorReadsOf table real simRest).length ≤ Nr)
    (hPatchLen : ∀ table real simRest, (earlierPatchesOf table real simRest).length ≤ calls * Pcap)
    (hPriorCausal : ∀ table real simRest seed,
      (slotSys real (replaceSeed simRest owner seed)).priorReads table = priorReadsOf table real simRest ∧
      (slotSys real (replaceSeed simRest owner seed)).earlierPatches table = earlierPatchesOf table real simRest)
    (hLeafInReads : ∀ table real simRest seed,
      let j := rowOf table real simRest
      let Pj := P j
      LevelPriorHit (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
        Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
        (viewOf table real simRest) seed.simCoins (digOf table real simRest) id (seed.tapes j)),
        z.1 ∈ priorReadsOf table real simRest ++ earlierPatchesOf table real simRest)
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ table real simRest seed,
      let j := rowOf table real simRest
      LevelSelfColl (slotSys real (replaceSeed simRest owner seed)) table 0 →
      ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.tapes j k).tc p₁ ≠ leafCoord (seed.tapes j k).tc p₂ ∧
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₁) =
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₂)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun real =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun sim =>
          indicator (SlotStale (slotSys real sim) table)))) ≤
      (Nr + calls * Pcap : ℚ) * epsPProved +
      (internalNodesPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
  let SL := Multi.tableSeedLaw P wallet
  let TL := tapeLaw SL calls
  let U := uniformLaw (↥D → State)
  let cStep : ℚ := (childLevelsPerCall : ℚ) *
    ((pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256))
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
  have h0 := lawInd_level0_stale_bound P D calls Nr Pcap rest wallet hN owner slotSys rowOf viewOf digOf
    priorReadsOf earlierPatchesOf hPriorLen hPatchLen hPriorCausal hLeafInReads leafCoord hLeafSelfColl
  calc expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          indicator (SlotStale (slotSys real sim) table))))
      = expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
          indicator (SlotStale (slotSys real sim) table)))) := hcomm1
    _ ≤ expectation TL (fun real => expectation TL (fun sim => expectation U (fun table =>
          indicator (LevelStale (slotSys real sim) table 0)))) + cStep := hstep
    _ = expectation U (fun table => expectation TL (fun real => expectation TL (fun sim =>
          indicator (LevelStale (slotSys real sim) table 0)))) + cStep := by rw [hcomm0]
    _ ≤ ((Nr + calls * Pcap : ℚ) * epsPProved +
         (pathsPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) + cStep :=
        add_le_add h0 (le_refl cStep)
    _ = (Nr + calls * Pcap : ℚ) * epsPProved +
        (internalNodesPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256) := by
        simp only [cStep, childLevelsPerCall, pathsPerCall, internalNodesPerCall]
        push_cast; ring

/-- Off-`SlotStale` internal node hit bound lifted to `MultiRpl.lawInd`. -/
theorem lawInd_offStale_nodeHit_bound
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr Pcap : Nat) (defaultState : State)
    (rest : MultiCampaign.Rest P)
    (wallet : Law PC50)
    (slotSys : (Fin calls → Seed P) → (Fin calls → Seed P) → CallSlotSystem D)
    (hAdaptive : ∀ real sim, AdaptiveSound Nr calls Pcap defaultState (slotSys real sim)) :
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun real =>
        expectation (tapeLaw (Multi.tableSeedLaw P wallet) calls) (fun sim =>
          indicator (¬ SlotStale (slotSys real sim) table ∧
            ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
              (slotSys real sim).nodeAddrAt defaultState table p h ∈ (slotSys real sim).earlierPatches table)))) ≤
      (internalNodesPerCall : ℚ) * ((calls * Pcap : ℚ) / (2 : ℚ)^256) := by
  let SL := Multi.tableSeedLaw P wallet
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
          ((internalNodesPerCall : ℚ) * ((calls * Pcap : ℚ) / (2 : ℚ)^256)))) := by
        apply ManySpend.FiniteLaw.expectation_mono; intro real
        apply ManySpend.FiniteLaw.expectation_mono; intro sim
        exact uniformLaw_offStale_nodeHit_le hBytesInj (hAdaptive real sim)
    _ = (internalNodesPerCall : ℚ) * ((calls * Pcap : ℚ) / (2 : ℚ)^256) := by
        simp [ManySpend.FiniteLaw.expectation_const]

/-- Table-provider `EarlierBelowRootPatchBoundD` under `MultiRpl.lawInd` with NO `hSlotFresh`
and ZERO `m`-dependence in `B4Prime calls Nr Pcap`. -/
theorem earlier_below_root_patch_boundD_guarded_lawInd
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr Pcap : Nat) (defaultState : State)
    (rest : MultiCampaign.Rest P)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (shownByD : HonestCall.Draw Unit Bytes State (Seed P) → Nat → Prop)
    (installedBy : HonestCall.Draw Unit Bytes State (Seed P) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : HonestCall.Draw Unit Bytes State (Seed P) → Nat → List (Bytes × State × Nat))
    (call : HonestCall.Draw Unit Bytes State (Seed P) → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hCallsBelow : ∀ d owner, shownByD d owner → owner < calls)
    (slotSys : Fin calls → (Fin calls → Seed P) → (Fin calls → Seed P) → CallSlotSystem D)
    (hAdaptive : ∀ owner real sim, AdaptiveSound Nr calls Pcap defaultState (slotSys owner real sim))
    (rowOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → Fin m)
    (viewOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → PublicView)
    (digOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → State)
    (priorReadsOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (earlierPatchesOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (hPriorLen : ∀ owner table real simRest, (priorReadsOf owner table real simRest).length ≤ Nr)
    (hPatchLen : ∀ owner table real simRest, (earlierPatchesOf owner table real simRest).length ≤ calls * Pcap)
    (hOwnerCausal : ∀ owner table real simRest seed,
      let j := rowOf owner table real simRest
      let Pj := P j
      (slotSys owner real (replaceSeed simRest owner seed)).priorReads table = priorReadsOf owner table real simRest ∧
      (slotSys owner real (replaceSeed simRest owner seed)).earlierPatches table = earlierPatchesOf owner table real simRest ∧
      (LevelPriorHit (slotSys owner real (replaceSeed simRest owner seed)) table 0 →
        ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
          Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
          (viewOf owner table real simRest) seed.simCoins (digOf owner table real simRest) id (seed.tapes j)),
          z.1 ∈ priorReadsOf owner table real simRest ++ earlierPatchesOf owner table real simRest))
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ owner table real simRest seed,
      let j := rowOf owner table real simRest
      LevelSelfColl (slotSys owner real (replaceSeed simRest owner seed)) table 0 →
      ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.tapes j k).tc p₁ ≠ leafCoord (seed.tapes j k).tc p₂ ∧
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₁) =
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₂))
    (hHitCover : ∀ (owner : Fin calls) table real sim,
      let d := drawOfInd P D calls rest table real sim
      (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
        LevelPriorHit (slotSys owner real sim) table 0) ∧
      (¬ SlotStale (slotSys owner real sim) table →
        NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
        ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
          (slotSys owner real sim).nodeAddrAt defaultState table p h ∈
            (slotSys owner real sim).earlierPatches table)) :
    EarlierBelowRootPatchBoundD HonestCall.Draw.oracle
      (lawInd P D calls rest wallet).mass
      shownByD installedBy rootShape patchesBeforeCall call (B4Prime calls Nr Pcap) := by
  let L := lawInd P D calls rest wallet
  let SL := Multi.tableSeedLaw P wallet
  let TL := tapeLaw SL calls
  let U := uniformLaw (↥D → State)
  unfold EarlierBelowRootPatchBoundD
  rw [mass_expectation, lawInd_expectation]
  have hpt : ∀ table real sim,
      indicator (EarlierBelowRootPatchHitD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call
        (drawOfInd P D calls rest table real sim)) ≤
      ∑ i : Fin calls,
        (indicator (SlotStale (slotSys i real sim) table) +
         indicator (¬ SlotStale (slotSys i real sim) table ∧
           ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
             (slotSys i real sim).nodeAddrAt defaultState table p h ∈ (slotSys i real sim).earlierPatches table)) := by
    intro table real sim
    let d := drawOfInd P D calls rest table real sim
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
            have hslot := (hHitCover i table real sim).2 hst hnodeHit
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
            (drawOfInd P D calls rest table real sim)))))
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
          (((Nr + calls * Pcap : ℚ) * epsPProved +
            (internalNodesPerCall : ℚ) * ((Nr + calls * Pcap + internalNodesPerCall : ℚ) / (2 : ℚ)^256)) +
           (internalNodesPerCall : ℚ) * ((calls * Pcap : ℚ) / (2 : ℚ)^256)) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add
          (lawInd_slotStale_bound P hBytesInj D calls Nr Pcap defaultState rest wallet hN i
            (slotSys i) (hAdaptive i) (rowOf i) (viewOf i) (digOf i) (priorReadsOf i) (earlierPatchesOf i)
            (hPriorLen i) (hPatchLen i)
            (fun table real simRest seed => ⟨(hOwnerCausal i table real simRest seed).1, (hOwnerCausal i table real simRest seed).2.1⟩)
            (fun table real simRest seed => (hOwnerCausal i table real simRest seed).2.2)
            leafCoord (hLeafSelfColl i))
          (lawInd_offStale_nodeHit_bound P hBytesInj D calls Nr Pcap defaultState rest wallet (slotSys i) (hAdaptive i))
    _ = B4Prime calls Nr Pcap := by
        simp [B4Prime, Finset.sum_const, nsmul_eq_mul]; ring

/-- Row-dispatched form taking a 4-argument slot system `(owner, real, sim, row)` directly,
with `rowAt` selecting the row from the oracle table and `rowOf` witnessing independence of `sim owner`. -/
theorem earlier_below_root_patch_boundD_guarded_lawInd_rowDispatch
    (hBytesInj : Function.Injective (bytes : State → Bytes))
    (D : Finset Bytes) (calls Nr Pcap : Nat) (defaultState : State)
    (rest : MultiCampaign.Rest P)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (shownByD : HonestCall.Draw Unit Bytes State (Seed P) → Nat → Prop)
    (installedBy : HonestCall.Draw Unit Bytes State (Seed P) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : HonestCall.Draw Unit Bytes State (Seed P) → Nat → List (Bytes × State × Nat))
    (call : HonestCall.Draw Unit Bytes State (Seed P) → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (hCallsBelow : ∀ d owner, shownByD d owner → owner < calls)
    (slotSysRow : Fin calls → (Fin calls → Seed P) → (Fin calls → Seed P) → Fin m → CallSlotSystem D)
    (rowAt : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → Fin m)
    (hAdaptive : ∀ owner real sim,
      AdaptiveSound Nr calls Pcap defaultState
        (dispatchSlotSys (slotSysRow owner real sim) (fun table => rowAt owner table real sim)))
    (rowOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → Fin m)
    (viewOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → PublicView)
    (digOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → State)
    (priorReadsOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (earlierPatchesOf : Fin calls → (↥D → State) → (Fin calls → Seed P) → (Fin calls → Seed P) → List Bytes)
    (hPriorLen : ∀ owner table real simRest, (priorReadsOf owner table real simRest).length ≤ Nr)
    (hPatchLen : ∀ owner table real simRest, (earlierPatchesOf owner table real simRest).length ≤ calls * Pcap)
    (hOwnerCausal : ∀ owner table real simRest seed,
      let j := rowOf owner table real simRest
      let Pj := P j
      let S := dispatchSlotSys (slotSysRow owner real (replaceSeed simRest owner seed))
        (fun t => rowAt owner t real (replaceSeed simRest owner seed))
      S.priorReads table = priorReadsOf owner table real simRest ∧
      S.earlierPatches table = earlierPatchesOf owner table real simRest ∧
      (LevelPriorHit S table 0 →
        ∃ z ∈ outputReads62 (callDraw pivot Pj.g Pj.base Pj.words (protocolLayout Pj) Pj.tower Pj.ext
          Pj.terminal Pj.queryPoint Pj.foldPoint Pj.earlyGuard Pj.traceGuard Pj.guard4
          (viewOf owner table real simRest) seed.simCoins (digOf owner table real simRest) id (seed.tapes j)),
          z.1 ∈ priorReadsOf owner table real simRest ++ earlierPatchesOf owner table real simRest))
    (leafCoord : ∀ (tc : ReplayTC → State), Fin pathsPerCall →
      PublicTR (decodePublic40 (publicTCReader tc)).queries)
    (hLeafSelfColl : ∀ owner table real simRest seed,
      let j := rowOf owner table real simRest
      let S := dispatchSlotSys (slotSysRow owner real (replaceSeed simRest owner seed))
        (fun t => rowAt owner t real (replaceSeed simRest owner seed))
      LevelSelfColl S table 0 →
      ∃ (k : Fin PTOP.CallLawPivot.K) (p₁ p₂ : Fin pathsPerCall),
        leafCoord (seed.tapes j k).tc p₁ ≠ leafCoord (seed.tapes j k).tc p₂ ∧
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₁) =
        (seed.tapes j k).tr (leafCoord (seed.tapes j k).tc p₂))
    (hHitCover : ∀ (owner : Fin calls) table real sim,
      let d := drawOfInd P D calls rest table real sim
      let S := dispatchSlotSys (slotSysRow owner real sim) (fun t => rowAt owner t real sim)
      (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
        LevelPriorHit S table 0) ∧
      (¬ SlotStale S table →
        NodeHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val d →
        ∃ (p : Fin pathsPerCall) (h : Fin levelsPerCall),
          S.nodeAddrAt defaultState table p h ∈ S.earlierPatches table)) :
    EarlierBelowRootPatchBoundD HonestCall.Draw.oracle
      (lawInd P D calls rest wallet).mass
      shownByD installedBy rootShape patchesBeforeCall call (B4Prime calls Nr Pcap) :=
  earlier_below_root_patch_boundD_guarded_lawInd P hBytesInj D calls Nr Pcap defaultState rest wallet hN
    shownByD installedBy rootShape patchesBeforeCall call hCallsBelow
    (fun owner real sim => dispatchSlotSys (slotSysRow owner real sim) (fun t => rowAt owner t real sim))
    hAdaptive rowOf viewOf digOf priorReadsOf earlierPatchesOf hPriorLen hPatchLen
    hOwnerCausal leafCoord hLeafSelfColl hHitCover

end AdaptiveB4Table
end ManySpend.MultiRpl.B4.Guarded

#print axioms ManySpend.MultiRpl.B4.Guarded.lawInd_level0_stale_bound
#print axioms ManySpend.MultiRpl.B4.Guarded.lawInd_slotStale_bound
#print axioms ManySpend.MultiRpl.B4.Guarded.lawInd_offStale_nodeHit_bound
#print axioms ManySpend.MultiRpl.B4.Guarded.earlier_below_root_patch_boundD_guarded_lawInd
#print axioms ManySpend.MultiRpl.B4.Guarded.earlier_below_root_patch_boundD_guarded_lawInd_rowDispatch
