import RplRoot3Defs
import RplRoot2EarlierBound
import PublicTapeSelected

/-! Discharging `hLeafFresh` under `lawInd` from `simFresh_raw`:
1. `rplRootCall_leaf_in_outputReads62`: every below-root leaf address
   `openingLeaf p` (`p ∈ (rplRootCall ...).ownPaths`) appears in `outputReads62 (callDraw ...)`.
2. `drawOfInd` / `lawInd` / `lawInd_expectation`: copied identically from `pv-ms-rpl`
   (`RplLawInd.lean:48-75`).
3. `lawInd_selected`: under `lawInd`, the simulator coins `sim owner` at ordinal
   `owner : Fin n` are independent of `(table, real, {sim j | j ≠ owner})` and have
   marginal law `seedLaw wallet` (derived from `lawInd_expectation` + `tapeLaw_selected`).
4. `lawInd_leafHit_bound`: discharges `hLeafFresh` for `LeafHitAtD` at bound
   `(calls * 120) * epsPProved` from `simFresh_raw`, `rplRootCall_leaf_in_outputReads62`,
   and `lawInd_selected`, under `NonceAtom wallet` and the causal-prefix coupling
   `hOwnerCausal` (`patchesBeforeCall`, `v`, `dig` independent of `sim owner`,
   `patchesBeforeCall.length ≤ calls * 120`, and `call` matching `rplRootCall`). -/
noncomputable section
open Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
namespace ManySpend.Rpl.Root3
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
open ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2
open ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign
open ManySpend.FiniteLaw ManySpend.SimFresh
open scoped BigOperators

theorem openingLeaf_childOf {A D : Type} {n : Nat} (p : Opening A D (n + 1)) :
    openingLeaf (childOf p) = openingLeaf p := by
  cases p <;> rfl

theorem openingLeaf_path {A D : Type} (a : A) (siblings : Nat → D) :
    ∀ (n pos : Nat), openingLeaf (path a siblings n pos) = a
  | 0, _ => rfl
  | n + 1, pos => by
    simp only [path]
    split_ifs
    · exact openingLeaf_path a siblings n pos
    · exact openingLeaf_path a siblings n (pos - 2^n)

/-- Leaf-level hit event for delivery-keyed `EarlierBelowRootPatchHitD`. -/
def LeafHitAtD
    {Draw : Type}
    (oracleOf : Draw → (Bytes → State))
    (shownByD : Draw → Nat → Prop)
    (installedBy : Draw → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : Draw → Nat → List (Bytes × State × Nat))
    (call : Draw → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Nat) (d : Draw) : Prop :=
  ∃ addr, shownByD d owner ∧ installedBy d owner addr ∧ rootShape addr ∧
    ∃ p ∈ (call d (oracleOf d) owner addr).ownPaths,
      openingLeaf p ∈ (patchesBeforeCall d owner).map Prod.fst

section LeafFresh
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

/-- Every below-root leaf address along `rplRootCall.ownPaths` is recorded in
`outputReads62 (callDraw ...)` (via `leafReads10` inside `replayLogX`). -/
theorem rplRootCall_leaf_in_outputReads62
    (v : PublicView) (pc : PC50) (dig : State)
    (tape : Tape pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State))
    (h : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)))
    (H : Bytes → State) (s : OracleState Bytes State) (t : Fin 3)
    (p : Opening Bytes State 17)
    (hp : p ∈ (rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
      tape j pub H s t).ownPaths) :
    ∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape), z.1 = openingLeaf p := by
  have hout : outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape) = replay := by
    rw [h]; rfl
  have hrep : ∃ (tr : TreeReader),
      replay = replayLogX v.publicInput pub v.variant dig (publicCoins pc j.val).1
        (publicTCReader (tape j).tc) tr := by
    unfold callDraw callOutcome at h
    cases ho : runRetry (attemptDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v pc dig id) retry31 PTOP.CallLawPivot.K 0 tape with
    | none => rw [ho] at h; simp [modelOutput31] at h
    | some r =>
      obtain ⟨i, out⟩ := r
      rw [ho] at h
      have hstep := runRetry_at _ _ _ _ _ i out ho
      rw [Nat.zero_add] at hstep
      cases out with
      | inl tag => simp [modelOutput31] at h
      | inr op =>
        cases op with
        | none => simp [modelOutput31] at h
        | some o =>
          simp only [modelOutput31, Sum.inr.injEq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          unfold attemptDraw at hstep
          obtain ⟨_, y, hy⟩ := render_published _ _ _ _ _ _ _ (pub, replay) hstep
          have hp1 := congrArg Prod.fst hy
          have hp2 := congrArg Prod.snd hy
          simp only [publicPublication, publicPublish, id_eq] at hp1 hp2
          exact ⟨_, by rw [hp2, ← hp1]⟩
  obtain ⟨tr, hreplay⟩ := hrep
  dsimp only [rplRootCall] at hp
  rw [published_own_eq] at hp
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp0
  rw [openingLeaf_childOf, openingLeaf_path]
  rw [hout, hreplay]
  have hl : (opening q t).leaf ∈ openedLeaves10 pub :=
    List.mem_flatMap.mpr ⟨q, hq, by fin_cases t <;> simp [opening]⟩
  have hlr : ∃ z ∈ leafReads10 v.publicInput ⟨pub, transcriptAnswersX (publicTCReader (tape j).tc)⟩,
      z.1 = AspisRR.Fixed.saltedLeafAddress (opening q t).leaf.tag (opening q t).leaf.payload (opening q t).leaf.salt :=
    ⟨_, List.mem_map.mpr ⟨(opening q t).leaf, hl, rfl⟩, rfl⟩
  obtain ⟨z, hz, hz1⟩ := hlr
  refine ⟨z, ?_, hz1⟩
  simp only [replayLogX, transcriptLogX, List.mem_append]
  exact Or.inl (Or.inl (Or.inr hz))

/-- Copied identically from `pv-ms-rpl` (`RplLawInd.lean:48-55`). -/
def drawOfInd (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State)
    (real sim : Fin n → S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) :=
  { drawOf pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real with
    simSamplerCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim
    simCodeCoins := seedAt pivot g base words layout tower ext terminal queryPoint foldPoint rest.tailSeed sim }

/-- Copied identically from `pv-ms-rpl` (`RplLawInd.lean:59-65`). -/
def lawInd (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50) :
    Law (HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint)) :=
  bind (uniformLaw (↥D → State)) (fun table =>
    bind (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun real =>
      push (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n)
        (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real)))

theorem lawInd_expectation (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (test : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) test =
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun real =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun sim =>
          test (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real sim)))) := by
  simp only [lawInd, expectation_bind, expectation_push]

/-- Independence factorization of `lawInd` at a single simulator call ordinal `owner : Fin n`:
`sim owner` is drawn from `seedLaw wallet` independently of `(table, real, {sim j | j ≠ owner})`. -/
theorem lawInd_selected (D : Finset Bytes) (n : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint) (wallet : Law PC50)
    (owner : Fin n)
    (test : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → ℚ) :
    expectation (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest wallet) test =
    expectation (uniformLaw (↥D → State)) (fun table =>
      expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun real =>
        expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n) (fun simRest =>
          expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) (fun seed =>
            test (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint D n rest table real
              (replaceSeed simRest owner seed)))))) := by
  rw [lawInd_expectation]
  apply congrArg (expectation (uniformLaw (↥D → State)))
  funext table
  apply congrArg (expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n))
  funext real
  exact tapeLaw_selected (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) n owner _

/-- Discharge of `hLeafFresh` under `lawInd`:
for each call `owner : Fin calls`, because `sim owner` is independent of `(table, real, {sim j | j ≠ owner})`
under `lawInd` (`lawInd_selected`), conditioning on `(table, real, simRest)` fixes the earlier patch
address list `R` (`R.length ≤ calls * 120`) and call inputs `(v, dig)`, and `simFresh_raw` bounds
the hit probability by `R.length * epsPProved ≤ (calls * 120) * epsPProved`. -/
theorem lawInd_leafHit_bound
    (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (wallet : Law PC50) (hN : NonceAtom wallet)
    (shownByD : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Prop)
    (installedBy : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → Bytes → Prop)
    (rootShape : Bytes → Prop)
    (patchesBeforeCall : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → Nat → List (Bytes × State × Nat))
    (call : HonestCall.Draw Unit Bytes State (S pivot g base words layout tower ext terminal queryPoint foldPoint) → (Bytes → State) → Nat → Bytes → ProviderRootCall)
    (owner : Fin calls)
    (viewOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → PublicView)
    (digOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → State)
    (earlierPatchesOf : (↥D → State) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) →
      (Fin calls → S pivot g base words layout tower ext terminal queryPoint foldPoint) → List Bytes)
    (hPatchLen : ∀ table real simRest, (earlierPatchesOf table real simRest).length ≤ calls * 120)
    (hOwnerCausal : ∀ table real simRest seed addr,
      let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real (replaceSeed simRest owner seed)
      shownByD d owner.val →
      installedBy d owner.val addr →
      rootShape addr →
      (patchesBeforeCall d owner.val).map Prod.fst = earlierPatchesOf table real simRest ∧
      ∃ j pub replay s t,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 (viewOf table real simRest) seed.simCoins (digOf table real simRest) id seed.publicTape
          = .inr (some (j, pub, replay)) ∧
        call d d.oracle owner.val addr =
          rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
            seed.publicTape j pub d.oracle s t) :
    (lawInd pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet).mass
      (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val) ≤
      (calls * 120 : ℚ) * epsPProved := by
  rw [mass_expectation, lawInd_selected pivot g base words layout tower ext terminal queryPoint foldPoint D calls rest wallet owner]
  have heps : (0 : ℚ) ≤ epsPProved := by
    rw [epsPProved_eq]; positivity
  have hinner : ∀ table real simRest,
      expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
        (fun seed => indicator (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val
          (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
            D calls rest table real (replaceSeed simRest owner seed)))) ≤
      (calls * 120 : ℚ) * epsPProved := by
    intro table real simRest
    let v := viewOf table real simRest
    let dig := digOf table real simRest
    let R := earlierPatchesOf table real simRest
    have hpt : ∀ seed,
        indicator (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val
          (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
            D calls rest table real (replaceSeed simRest owner seed))) ≤
        indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R) := by
      intro seed
      by_cases hhit : LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val
          (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
            D calls rest table real (replaceSeed simRest owner seed))
      · obtain ⟨addr, hshown, hinst, hroot, p, hp, hmem⟩ := hhit
        obtain ⟨hR, j, pub, replay, s, t, hdraw, hcall⟩ := hOwnerCausal table real simRest seed addr hshown hinst hroot
        rw [hcall] at hp
        rw [hR] at hmem
        obtain ⟨z, hz, hz1⟩ := rplRootCall_leaf_in_outputReads62 pivot g base words layout tower ext
          terminal queryPoint foldPoint earlyGuard traceGuard guard4 v seed.simCoins dig seed.publicTape
          j pub replay hdraw _ s t p hp
        have hex : ∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R :=
          ⟨z, hz, by rwa [hz1]⟩
        simp only [indicator, hex, ite_true]
        split_ifs <;> norm_num
      · simp only [indicator, hhit, ite_false]
        split_ifs <;> norm_num
    have hlen : (R.length : ℚ) ≤ (calls * 120 : ℚ) := by
      exact_mod_cast hPatchLen table real simRest
    calc expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
          (fun seed => indicator (LeafHitAtD HonestCall.Draw.oracle shownByD installedBy rootShape patchesBeforeCall call owner.val
            (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
              D calls rest table real (replaceSeed simRest owner seed))))
        ≤ expectation (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet)
            (fun seed => indicator (∃ z ∈ outputReads62 (callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape), z.1 ∈ R)) :=
          ManySpend.FiniteLaw.expectation_mono _ _ _ hpt
      _ ≤ (R.length : ℚ) * epsPProved :=
          simFresh_raw pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 wallet hN v dig R
      _ ≤ (calls * 120 : ℚ) * epsPProved :=
          mul_le_mul_of_nonneg_right hlen heps
  calc _ ≤ expectation (uniformLaw (↥D → State)) (fun table =>
            expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls) (fun real =>
              expectation (tapeLaw (seedLaw pivot g base words layout tower ext terminal queryPoint foldPoint wallet) calls)
                (fun _ => (calls * 120 : ℚ) * epsPProved))) := by
          apply ManySpend.FiniteLaw.expectation_mono; intro table
          apply ManySpend.FiniteLaw.expectation_mono; intro real
          apply ManySpend.FiniteLaw.expectation_mono; intro simRest
          exact hinner table real simRest
    _ = (calls * 120 : ℚ) * epsPProved := by
          simp only [expectation_const]

end LeafFresh

#print axioms openingLeaf_childOf
#print axioms openingLeaf_path
#print axioms rplRootCall_leaf_in_outputReads62
#print axioms lawInd_expectation
#print axioms lawInd_selected
#print axioms lawInd_leafHit_bound
end ManySpend.Rpl.Root3
