import AspisRRSeamGeneric
import AspisRRFixBProv
import RplProvider
import RplPremLabels
import RplPremB2aFrames
import RplPremClassified
import RplRootData

/-! Real-provider seam (`seam2`, Call part) for `ManySpend.Rpl.provider`:
`toSoundnessCall`, `defaultRplCall`, `rplCall`, `rplCallS`, `rplCombinedLabels`,
`rpl_patchAnswersCoinOnly_combined`, `fixedCallTargets_mem_coinTargets_combined`,
`rpl_shown_call_decomp`, `rpl_hCallMatch`, and `rpl_hCallMatch_combined`. -/

set_option autoImplicit false
noncomputable section
open Classical

namespace AspisRR.Seam2

open HonestCall HonestCall.Rev2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisRR.RealReuseKS AspisRR.RealDelivered AspisRR.RealSimSplit AspisRR.RealCoupling
open AspisRR.RealKSBridge AspisRR.RealSwap
open AspisRR.BlitzB2cW2 AspisRR.BlitzB2cW3
open AspisRR.BlitzAll5 (progOf)
open AspisRR.BlitzAll7 (journalBeforeCall patchesBeforeCall)
open AspisRR.SplitA AspisRR.FixB AspisRR.Seam.Generic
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
open ManySpend.Rpl ManySpend.Rpl.B2c
open ManySpend.RplPrem.Labels

/-! ### 1. Generic helpers -/

/-- Convert privacy-lane copied `ProviderRootCall` to soundness-lane `ProviderRootCall`. -/
def toSoundnessCall (rc : ManySpend.Rpl.Root.ProviderRootCall) :
    AspisRR.BlitzAll5.ProviderRootCall where
  root := rc.root
  left := rc.left
  right := rc.right
  auxiliary := rc.auxiliary
  ownPaths := rc.ownPaths
  opened := rc.opened
  oracle := rc.oracle

/-- Dummy fallback root call (never reached under `ShownByD ∧ InstalledBy ∧ RootShape`). -/
def defaultRplCall : ManySpend.Rpl.Root.ProviderRootCall where
  root := 0
  left := .sealed 0
  right := .sealed 0
  auxiliary := []
  ownPaths := []
  opened := ∅
  oracle := fun _ => 0

theorem progEval_bind {Q A R S : Type} (O : Q → A)
    (p : HonestCall.Program Q A R) (f : R → HonestCall.Program Q A S) :
    progEval O (p.bind f) =
      ((progEval O p).1 ++ (progEval O (f (progEval O p).2)).1,
       (progEval O (f (progEval O p).2)).2) := by
  induction p with
  | done r => simp [HonestCall.Program.bind, progEval]
  | ask q next ih => simp [HonestCall.Program.bind, progEval, ih (O q)]

theorem progEval_readTasks (O : Bytes → State) (tasks : List ManySpend.Rpl.Task)
    (tr : ManySpend.Rpl.TreeReader) :
    (progEval O (ManySpend.Rpl.readTasks tasks tr)).1 =
      (ManySpend.Rpl.B2c.execute O tasks tr).2.map Prod.snd ∧
    (progEval O (ManySpend.Rpl.readTasks tasks tr)).2 =
      (ManySpend.Rpl.B2c.execute O tasks tr).1 := by
  induction tasks generalizing tr with
  | nil => exact ⟨rfl, rfl⟩
  | cons task rest ih =>
    simp only [ManySpend.Rpl.readTasks, progEval, ManySpend.Rpl.B2c.execute, List.map_cons]
    obtain ⟨h1, h2⟩ := ih (ManySpend.Rpl.setLabel tr task.target (O (task.address tr)))
    exact ⟨congrArg (List.cons _) h1, h2⟩

theorem progEval_returns {Q A R : Type} (O : Q → A) (p : HonestCall.Program Q A R) :
    AspisRR.RealDelivered.returns p (progEval O p).2 := by
  induction p with
  | done r => rfl
  | ask q next ih => exact ⟨O q, ih (O q)⟩

private theorem rplFrame40_imp_shape40 (x : AspisRR.Public) (q : Bytes)
    (h : ManySpend.RplPrem.B2a.TranscriptFrame40 x q) :
    AspisRR.SplitA.TranscriptShape40 q := by
  rcases h with ⟨root, rfl⟩ | ⟨s, row, payload, hrow, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
  · exact Or.inr (Or.inl ⟨x, root, rfl⟩)
  · exact Or.inl ⟨s, row, payload, hrow, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨s, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x.tag, s, rfl⟩)))

/-- Unconditional (no `x.tag = 2` assumption): every entry of `transcriptLogX` has
`TranscriptShape40`, hence cannot satisfy `RootShape`. -/
theorem transcriptLogX_shape40 (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) :
    ∀ qa ∈ PTOP.ComposeReplayX.transcriptLogX x pub tc,
      AspisRR.SplitA.TranscriptShape40 qa.1 := by
  let g : GamePublication := ⟨pub, transcriptAnswersX tc⟩
  have hs : ∀ qa ∈ [(AspisRR.Repaired.frameAddress x (.start pub.roots.1), g.answer10 0)],
      AspisRR.SplitA.TranscriptShape40 qa.1 := by
    intro qa h
    simp only [List.mem_singleton] at h
    subst qa
    exact Or.inr (Or.inl ⟨x, pub.roots.1, rfl⟩)
  have hr : ∀ qa ∈ (List.range 27).flatMap (fun r => (semanticRow10 g r).reads x),
      AspisRR.SplitA.TranscriptShape40 qa.1 := by
    intro qa h
    obtain ⟨r, hm, hr⟩ := List.mem_flatMap.mp h
    have rb := List.mem_range.mp hm
    exact rplFrame40_imp_shape40 x qa.1 (ManySpend.RplPrem.B2a.row_frame40 x _ (by change r < 40; omega) qa hr)
  have ht : ∀ qa ∈ [((OpeningFrame5.start 2 (g.answer10 81)).address, g.answer10 82)],
      AspisRR.SplitA.TranscriptShape40 qa.1 := by
    intro qa h
    simp only [List.mem_singleton] at h
    subst qa
    have hd : PVSim.Prelude.ascii "UNPROVED:R1:PRIVATE-SALTED:P3" =
        AspisR1.RawTranscriptFrameBytes.openingDomain := by decide +kernel
    refine Or.inr (Or.inr (Or.inr (Or.inr ⟨2, g.answer10 81, ?_⟩)))
    simp only [OpeningFrame5.address, AspisR1.RawTranscriptFrameBytes.reseed, hd]
  have ho : ∀ qa ∈ (List.range' 27 4).flatMap (fun r => (openingRow10 g r).reads),
      AspisRR.SplitA.TranscriptShape40 qa.1 := by
    intro qa h
    obtain ⟨r, hm, hr⟩ := List.mem_flatMap.mp h
    have rb := List.mem_range'.mp hm
    exact rplFrame40_imp_shape40 x qa.1 (ManySpend.RplPrem.B2a.block_frame40 x _ (by change r < 40; omega) qa hr)
  have hq : ∀ qa ∈ (scanner10 g).reads,
      AspisRR.SplitA.TranscriptShape40 qa.1 := by
    intro qa h
    change qa ∈ _ :: _ at h
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl ⟨(scanner10 g).before, 31, _, by omega, rfl⟩
    · obtain ⟨r, _, hr⟩ := List.mem_flatMap.mp h
      exact rplFrame40_imp_shape40 x qa.1 (ManySpend.RplPrem.B2a.pair_frame40 x _ qa hr)
  have happ : ∀ xs ys : List (Bytes × State),
      (∀ qa ∈ xs, AspisRR.SplitA.TranscriptShape40 qa.1) →
      (∀ qa ∈ ys, AspisRR.SplitA.TranscriptShape40 qa.1) →
      ∀ qa ∈ xs ++ ys, AspisRR.SplitA.TranscriptShape40 qa.1 := fun _ _ hx hy qa h =>
    (List.mem_append.mp h).elim (hx qa) (hy qa)
  exact happ _ _ (happ _ _ (happ _ _ (happ _ _ (happ _ _ hs hr) ht) ho) hq)
    (fun qa h => rplFrame40_imp_shape40 x qa.1 (ManySpend.RplPrem.B2a.block_frame40 x _ (by change 32 < 40; omega) qa h))

theorem transcriptLogX_not_root (x : AspisRR.Public) (pub : PVSim.Causal.Publication)
    (tc : PTOP.ComposeChallenge40P.Reader40) :
    ∀ qa ∈ PTOP.ComposeReplayX.transcriptLogX x pub tc,
      ¬ AspisRR.RealReuseKS.RootShape qa.1 :=
  fun qa hqa => AspisRR.SplitA.transcriptShape40_not_root qa.1 (transcriptLogX_shape40 x pub tc qa hqa)

theorem headReadsX_not_root (x : AspisRR.Public) (variant : Fin 256) (dig nonce : State)
    (tr : ManySpend.Rpl.TreeReader) :
    ∀ qa ∈ headReadsX x variant dig nonce tr,
      ¬ AspisRR.RealReuseKS.RootShape qa.1 := by
  intro qa hqa hroot
  have hc := ManySpend.RplPrem.head_classified x variant dig nonce tr qa hqa
  rcases hroot with ⟨l, r, hnode⟩
  have h18 : (qa.1.getD 0 0).val = 18 := by
    rw [hnode]; simp [AspisRR.Fixed.nodeAddress]
  rcases hc with ⟨x', v, dg, n, he⟩ | ⟨p, dg, n, he⟩
  · have h85 : (qa.1.getD 0 0).val = 85 := by
      rw [he]; simp [AspisRR.Fixed.precommitAddress]
    omega
  · have h97 : (qa.1.getD 0 0).val = 97 := by
      rw [he]; simp [AspisRR.Round121.bindingFrame, AspisRR.BlitzB2d.binding_domain]
    omega

theorem topPatches_mem_exists_rootPatch (tr : ManySpend.Rpl.TreeReader)
    (addr : Bytes) (a : State) (h : (addr, a) ∈ ManySpend.Rpl.topPatches tr) :
    ∃ t : Fin 3, addr = (ManySpend.Rpl.B2c.rootPatch tr t).1 := by
  obtain ⟨t, _, ht⟩ := List.mem_map.mp h
  exact ⟨t, (congrArg Prod.fst ht).symm⟩

/-! ### 2. Real-provider seam (`ManySpend.Rpl.provider`) -/

section RplSeam2
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : PTOP.SpecAttempt.Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)
    (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)
    (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)
    (family : Nat → ManySpend.Witness F) (policy : Request → Prop)
    (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
    (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
    (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
    (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)
    (exposed : Wire → List Bytes)

attribute [local irreducible] callDraw callStore tapeExpect simLaw

set_option hygiene false in
local notation "RPL" =>
  ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed

private abbrev DrawRpl :=
  HonestCall.Draw Unit Bytes State
    (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint)

private abbrev EnvRpl :=
  HonestCall.Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
    (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint)

private abbrev CampRpl (F : Type) :=
  HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit

/-- (1) Root call of a publishing `ManySpend.Rpl.provider` call, read off `simJournal` via
`callPrefixRun` (`simJournal_at_shownByD`). -/
def rplCall (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F)
    (d : DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (owner : Nat) (addr : Bytes) :
    ManySpend.Rpl.Root.ProviderRootCall :=
  let dH := { d with oracle := H }
  let z := callPrefixRun RPL Env () C owner dH
  match z.result with
  | .inl _ => defaultRplCall
  | .inr h =>
    let x := (RPL).base.publicOf d.family h.c h.r
    let v := adapterView variant available x h.ss
    let seed := d.simSamplerCoins owner
    let dig := effective z.final.patches H x.pubBytes
    match callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape with
    | .inr (some (j, pub, _)) =>
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries)
        (seed.publicTape j).tr
      let after := (execute (effective z.final.patches H) (treeTasks pub) before).1
      if ht : ∃ t : Fin 3, addr = (rootPatch after t).1 then
        ManySpend.Rpl.Root.rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
          seed.publicTape j pub H z.final (Classical.choose ht)
      else defaultRplCall
    | _ => defaultRplCall

/-- Same root call packaged into the soundness-lane `AspisRR.BlitzAll5.ProviderRootCall`. -/
def rplCallS (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F)
    (d : DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (owner : Nat) (addr : Bytes) :
    AspisRR.BlitzAll5.ProviderRootCall :=
  toSoundnessCall (rplCall pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    Env C d H owner addr)

/-- Coin-only combined per-call target list: the 960 patch answers (`allAttemptLabels`)
plus the 9,504 below-root frontier sibling labels (`fixedCallTargets`), both functions solely
of `sc.publicTape` (independent of oracle `H`, statement, store, context, and request). -/
def rplCombinedLabels (_ : Nat)
    (sc _ : ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    List State :=
  allAttemptLabels pivot g base words layout tower ext terminal queryPoint foldPoint sc.publicTape ++
  fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint sc.publicTape

theorem rplCombinedLabels_length (i : Nat)
    (sc cc : ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint) :
    (rplCombinedLabels pivot g base words layout tower ext terminal queryPoint foldPoint i sc cc).length = 10464 := by
  unfold rplCombinedLabels
  rw [List.length_append,
    allAttemptLabels_length pivot g base words layout tower ext terminal queryPoint foldPoint sc.publicTape,
    fixedCallTargets_length pivot g base words layout tower ext terminal queryPoint foldPoint sc.publicTape]

/-- `PatchAnswersCoinOnly` holds for `ManySpend.Rpl.provider` at `rplCombinedLabels` with
`P = 10464` (strictly extending `allAttemptLabels` of length `960`). -/
theorem rpl_patchAnswersCoinOnly_combined (n : Nat) :
    AspisRR.FixB.PatchAnswersCoinOnly RPL n 10464
      (rplCombinedLabels pivot g base words layout tower ext terminal queryPoint foldPoint) := by
  refine ⟨fun i _ sc cc => ?_, fun i _ c r x ss sc cc => ?_⟩
  · rw [rplCombinedLabels_length]
  · -- `sampler` is `.done ((sc.simCoins, sc.publicTape), ss)`
    have hpub := provider_publish_labels_coin_only pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation
      serialize variant available family policy familyTyped familyValid allocation initial simInitial
      cost charges exposed i c r x (sc.simCoins, sc.publicTape) ss cc
    have hfail := provider_failed_empty_patch pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation
      serialize variant available family policy familyTyped familyValid allocation initial simInitial
      cost charges exposed i c r x (sc.simCoins, sc.publicTape) ss cc
    have comb : ∀ {Q A R : Type} {P₁ P₂ P₃ : R → Prop} (p : HonestCall.Program Q A R),
        (∀ w, P₁ w → P₂ w → P₃ w) →
        ManySpend.RplPrem.AllOut P₁ p →
        ManySpend.RplPrem.AllOut P₂ p →
        AspisRR.RealReuse.AllOut P₃ p := by
      intro Q A R P₁ P₂ P₃ p h
      induction p with
      | done w => exact fun h1 h2 => h w h1 h2
      | ask q next ih => exact fun h1 h2 a => ih a (h1 a) (h2 a)
    change AspisRR.RealReuse.AllOut _ ((RPL).simulateP.code i c r x (sc.simCoins, sc.publicTape) ss cc)
    exact comb _ (fun w h1 h2 qa hqa => by
      cases hw : w.1.1 with
      | none => rw [h2 hw] at hqa; cases hqa
      | some pub =>
        exact List.mem_append.mpr (Or.inl (h1 pub hw qa hqa))) hpub hfail

/-- Every frontier target in `fixedCallTargets` of a shown call `owner` belongs to
`coinTargets calls rplCombinedLabels extra d` under `CallsBelow calls C`. -/
theorem fixedCallTargets_mem_coinTargets_combined
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (calls : Nat) (extra : List State)
    (hCalls : CallsBelow calls C)
    (d : DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (owner : Nat)
    (hshown : ShownByD (simJournal RPL Env () C { d with oracle := H }) owner) :
    ∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint
      (d.simSamplerCoins owner).publicTape,
      x ∈ AspisRR.FixB.coinTargets calls
        (rplCombinedLabels pivot g base words layout tower ext terminal queryPoint foldPoint) extra d := by
  have hlt : owner < calls :=
    callsBelow_of_shownByD RPL Env () calls C hCalls { d with oracle := H } owner hshown
  intro x hx
  unfold AspisRR.FixB.coinTargets
  apply List.mem_append.mpr
  right
  refine List.mem_flatMap.mpr ⟨⟨owner, hlt⟩, List.mem_finRange ⟨owner, hlt⟩, ?_⟩
  exact List.mem_append.mpr (Or.inr hx)

/-- Master decomposition at any delivered, root-shaped patch installation of `ManySpend.Rpl.provider`:
recovers the prefix halt state `h`, selected attempt `(j, pub, replay)`, tree index `t : Fin 3`,
exact equality `rplCall = rplRootCall`, `addr = (rootPatch after t).1`, and the exact read log
of `simulateP.code`. Holds for arbitrary `Env`, `C`, `d`, `H` (zero law or tag assumptions). -/
theorem rpl_shown_call_decomp
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F)
    (d : DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (H : Bytes → State) (owner : Nat) (addr : Bytes)
    (hshown : ShownByD (simJournal RPL Env () C { d with oracle := H }) owner)
    (hinst : InstalledBy (simJournal RPL Env () C { d with oracle := H }) owner addr)
    (hroot : AspisRR.RealReuseKS.RootShape addr) :
    let dH := { d with oracle := H }
    let J := simJournal RPL Env () C dH
    let z := callPrefixRun RPL Env () C owner dH
    ∃ (h : Halt AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit WalletStore WalletStore)
      (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication) (replay : List (Bytes × State)) (t : Fin 3),
      z.result = .inr h ∧
      @decide ((RPL).base.allowed h.c h.r) ((RPL).base.allowedDecidable h.c h.r) = true ∧
      patchesBeforeCall J owner = z.final.patches ∧
      let x := (RPL).base.publicOf d.family h.c h.r
      let v := adapterView variant available x h.ss
      let seed := d.simSamplerCoins owner
      let O := effective z.final.patches H
      let dig := O x.pubBytes
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries)
        (seed.publicTape j).tr
      let after := (execute O (treeTasks pub) before).1
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape =
        .inr (some (j, pub, replay)) ∧
      rplCall pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        Env C dH H owner addr =
        ManySpend.Rpl.Root.rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
          seed.publicTape j pub H z.final t ∧
      addr = (rootPatch after t).1 ∧
      (progEval O ((RPL).simulateP.code owner h.c h.r x
        (seed.simCoins, seed.publicTape) h.ss (d.simCodeCoins owner))).1 =
        (x.pubBytes, dig) :: (execute O (treeTasks pub) before).2.map Prod.snd := by
  dsimp only
  let dH := { d with oracle := H }
  let J := simJournal RPL Env () C dH
  let z := callPrefixRun RPL Env () C owner dH
  obtain ⟨h, hres, hal, hdel, hpatches, hpub_ex, hinst_mem⟩ :=
    simJournal_at_shownByD RPL Env () C owner dH hshown
  let x := (RPL).base.publicOf d.family h.c h.r
  let v := adapterView variant available x h.ss
  let seed := d.simSamplerCoins owner
  let O := effective z.final.patches H
  let dig := O x.pubBytes
  -- `(RPL).simulateP.sampler` is `.done ((seed.simCoins, seed.publicTape), h.ss)`
  -- and `(RPL).simulateP.code` is `.ask x.pubBytes fun dig => adapterProgram ...`
  have hzC_eq :
      progEval O ((RPL).simulateP.code owner h.c h.r x (seed.simCoins, seed.publicTape) h.ss (d.simCodeCoins owner)) =
      let pA := adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x h.ss seed.simCoins seed.publicTape dig
      ((x.pubBytes, dig) :: (progEval O pA).1, (progEval O pA).2) := by
    rfl
  -- Inspect `callDraw`
  cases ho : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape with
  | inl tag =>
    exfalso
    obtain ⟨pubw, hpubw⟩ := hpub_ex
    have hret := progEval_returns O (adapterProgram pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
      x h.ss seed.simCoins seed.publicTape dig)
    have hfail := adapter_failed_empty_patch pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
      x h.ss seed.simCoins seed.publicTape dig (fun j pub replay h' => by rw [ho] at h'; cases h')
      _ hret
    change (progEval O (adapterProgram pivot g base words layout tower ext terminal
      queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
      x h.ss seed.simCoins seed.publicTape dig)).2.1.1 = some pubw at hpubw
    rw [hfail.1] at hpubw; cases hpubw
  | inr opt =>
    cases opt with
    | none =>
      exfalso
      obtain ⟨pubw, hpubw⟩ := hpub_ex
      have hret := progEval_returns O (adapterProgram pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
        x h.ss seed.simCoins seed.publicTape dig)
      have hfail := adapter_failed_empty_patch pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
        x h.ss seed.simCoins seed.publicTape dig (fun j pub replay h' => by rw [ho] at h'; cases h')
        _ hret
      change (progEval O (adapterProgram pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
        x h.ss seed.simCoins seed.publicTape dig)).2.1.1 = some pubw at hpubw
      rw [hfail.1] at hpubw; cases hpubw
    | some triple =>
      rcases triple with ⟨j, pub, replay⟩
      let before := finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries)
        (seed.publicTape j).tr
      let after := (execute O (treeTasks pub) before).1
      have hpA :
          progEval O (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 serialize variant available x h.ss seed.simCoins seed.publicTape dig) =
          ((execute O (treeTasks pub) before).2.map Prod.snd,
           ((some (ManySpend2.AspisPublication.wire serialize x (replacePublication after pub)
              (publicCoins seed.simCoins j.val).1),
             transcriptLogX x (replacePublication after pub) (publicTCReader (seed.publicTape j).tc) ++
               headReadsX x v.variant dig (publicCoins seed.simCoins j.val).1 after ++ topPatches after),
            (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 variant available serialize x h.ss seed.simCoins seed.publicTape dig).2)) := by
        unfold adapterProgram
        dsimp only
        rw [ho, progEval_bind]
        simp only [progEval, List.append_nil]
        obtain ⟨hlog, hresTR⟩ := progEval_readTasks O (treeTasks pub) before
        dsimp only [before] at hlog hresTR
        rw [hlog, hresTR]
      obtain ⟨a, ha_mem⟩ := hinst_mem addr hinst
      change (addr, a) ∈ (progEval O (adapterProgram pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 serialize variant available
        x h.ss seed.simCoins seed.publicTape dig)).2.1.2 at ha_mem
      rw [hpA] at ha_mem
      dsimp only at ha_mem
      have htop : (addr, a) ∈ topPatches after := by
        rcases List.mem_append.mp ha_mem with h12 | h3
        · exfalso
          rcases List.mem_append.mp h12 with h1 | h2
          · exact transcriptLogX_not_root x (replacePublication after pub)
              (publicTCReader (seed.publicTape j).tc) (addr, a) h1 hroot
          · exact headReadsX_not_root x v.variant dig (publicCoins seed.simCoins j.val).1 after
              (addr, a) h2 hroot
        · exact h3
      have ht : ∃ t : Fin 3, addr = (rootPatch after t).1 :=
        topPatches_mem_exists_rootPatch after addr a htop
      let t := Classical.choose ht
      have haddr : addr = (rootPatch after t).1 := Classical.choose_spec ht
      refine ⟨h, j, pub, replay, t, hres, hal, hpatches, ho, ?_, haddr, ?_⟩
      · unfold rplCall
        have hdH_id : ({ dH with oracle := H } : DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint) = dH := rfl
        dsimp only
        rw [hdH_id]
        change (match z.result with
          | .inl _ => defaultRplCall
          | .inr h' => _) = _
        rw [hres]
        dsimp only
        rw [ho]
        dsimp only
        rw [dif_pos ht]
      · rw [hzC_eq]; dsimp only; rw [hpA]

/-- (2) Discharges `hCallMatch` of `ManySpend.Rpl.Root3.rpl_provider_root_data_cleanD_interface`
for arbitrary `Env`, `C`, `support`, and any `tgt` covering `fixedCallTargets`. -/
theorem rpl_hCallMatch
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F)
    (support : List (DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint))
    (tgt : DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint → List State)
    (hTgt : ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat),
      ShownByD (simJournal RPL Env () C { d with oracle := H }) owner →
      ∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint
        (d.simSamplerCoins owner).publicTape, x ∈ tgt d) :
    ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
      let dH := { d with oracle := H }
      ShownByD (simJournal RPL Env () C dH) owner →
      InstalledBy (simJournal RPL Env () C dH) owner addr →
      AspisRR.RealReuseKS.RootShape addr →
      ∃ v pc dig tape j pub replay s t,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) ∧
        rplCall pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed
          Env C dH H owner addr =
          ManySpend.Rpl.Root.rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
            tape j pub H s t ∧
        addr = (rootPatch (execute (HonestCall.Rev2.effective s.patches H) (treeTasks pub)
          (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries)
            (tape j).tr)).1 t).1 ∧
        s.patches = patchesBeforeCall (simJournal RPL Env () C dH) owner ∧
        (∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape,
          x ∈ tgt d) := by
  intro d hd H owner addr dH hshown hinst hroot
  obtain ⟨h, j, pub, replay, t, _, _, hpatches, hdraw, hrc, haddr, _⟩ :=
    rpl_shown_call_decomp pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C d H owner addr hshown hinst hroot
  let z := callPrefixRun RPL Env () C owner dH
  let x := (RPL).base.publicOf d.family h.c h.r
  let v := adapterView variant available x h.ss
  let seed := d.simSamplerCoins owner
  let dig := effective z.final.patches H x.pubBytes
  exact ⟨v, seed.simCoins, dig, seed.publicTape, j, pub, replay, z.final, t,
    hdraw, hrc, haddr, hpatches.symm, hTgt d hd H owner hshown⟩

/-- Concrete `hCallMatch` at `tgt := coinTargets calls rplCombinedLabels extra`:
only hypothesis is `CallsBelow calls C`. -/
theorem rpl_hCallMatch_combined
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (calls : Nat) (extra : List State)
    (support : List (DrawRpl pivot g base words layout tower ext terminal queryPoint foldPoint))
    (hCalls : CallsBelow calls C) :
    ∀ d ∈ support, ∀ (H : Bytes → State) (owner : Nat) (addr : Bytes),
      let dH := { d with oracle := H }
      ShownByD (simJournal RPL Env () C dH) owner →
      InstalledBy (simJournal RPL Env () C dH) owner addr →
      AspisRR.RealReuseKS.RootShape addr →
      ∃ v pc dig tape j pub replay s t,
        callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) ∧
        rplCall pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
          family policy familyTyped familyValid allocation initial simInitial cost charges exposed
          Env C dH H owner addr =
          ManySpend.Rpl.Root.rplRootCall pivot g base words layout tower ext terminal queryPoint foldPoint
            tape j pub H s t ∧
        addr = (rootPatch (execute (HonestCall.Rev2.effective s.patches H) (treeTasks pub)
          (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (tape j).tc)).queries)
            (tape j).tr)).1 t).1 ∧
        s.patches = patchesBeforeCall (simJournal RPL Env () C dH) owner ∧
        (∀ x ∈ fixedCallTargets pivot g base words layout tower ext terminal queryPoint foldPoint tape,
          x ∈ AspisRR.FixB.coinTargets calls
            (rplCombinedLabels pivot g base words layout tower ext terminal queryPoint foldPoint) extra d) :=
  rpl_hCallMatch pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges exposed
    Env C support _
    (fun d _ H owner hshown =>
      fixedCallTargets_mem_coinTargets_combined pivot g base words layout tower ext terminal
        queryPoint foldPoint earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation
        serialize variant available family policy familyTyped familyValid allocation initial simInitial
        cost charges exposed Env C calls extra hCalls d H owner hshown)


end RplSeam2

end AspisRR.Seam2
