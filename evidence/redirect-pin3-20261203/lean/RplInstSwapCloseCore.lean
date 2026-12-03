import RplInstSwapClosePrep

/-! Whole-call `SwapClose` theorem for `RP` vs `RP_L` under `callSwap`, off the
explicit bad event `SwapBad`:
- Same reply (`wire`),
- Same next simulator store (`WalletStore`),
- Same effective oracle and `Free` equivalence (`ViewEq`). -/
noncomputable section
open Classical
namespace ManySpend.RplSwapClose
open V1Close PTOP PTOP.ProtocolRecords PTOP.EarlyRows PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.LinkModel PTOP.ComposeArithmetic18P PTOP.ComposeReadback50P PTOP.ComposeArithmetic22P
open PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P PTOP.ComposeArithmetic25P
open PTOP.ComposeObligations26P PTOP.ComposeStaged32P PTOP.ComposeTerminal31P PTOP.ComposeInstance42P
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain PTOP.T1AssemblyPivot
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate57cP
open PTOP.ComposeChallenge40P PTOP.ComposeReplayX PTOP.ComposeFactor33P PTOP.AspisPrivacyCertificate62
open PTOP.SpecAttempt (Public)
open PVSim PVSim.Causal PVSim.Prelude AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisRR.Fixed HonestCall HonestCall.Rev2 HonestCall.RevPublic
open ManySpend.Rpl ManySpend.RplCoupling ManySpend.RplOrdered ManySpend.FiniteTree ManySpend.TraceFold
open ManySpend.PublicSampler ManySpend.PublicProvider
open ManySpend.RplSwapStateEq ManySpend.RplSwapReplayDecomp
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

attribute [local irreducible] callDraw callStore tapeExpect simLaw
attribute [local irreducible] publicTRPositions treeTasks taskAddressCarrier generatedAddressCarrier
attribute [local irreducible] publicTCReader Finset.univ attemptAddressCarrier

section Simulator
variable {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
    (pivot : Fin 10 → Bool) (g : Public F E (SemanticChallenges22 F) 10 64 22)
    (base : Subfield F) (words : CanonicalWords18 base)
    (layout : TraceLayoutObligation23 pivot g (TraceModelP.elig pivot g) (TraceModelP.depR pivot g))
    (tower : TowerBasis base) (ext : _root_.Equiv E5 E)
    (terminal : (Fin 3 → Fin 17 → F) → List F → SemanticChallenges22 F → F)
    (queryPoint : Nat → F × F) (foldPoint : Nat → E × E)
    (earlyGuard : List Q4 → Bool) (traceGuard guard4 : PublicChallenges7 → Bool)

variable (domain : Nat → F × F)
    (allocateWeights : OpeningMaterial21 → E5 → Bool)
    (allocateEvaluation : Vector5 256 → Bool)
    (serialize : PVSim.Causal.Serializer8)

variable (variant : AspisRR.Public → Fin 256)
    (available : AspisRR.Public → WalletStore → Nat → Fin 16 → Bool)

variable (family : Nat → Witness F) (policy : Request → Prop)
  (familyTyped : ∀ r, Allowed policy r → (family r.note).pre ∈ PTOP.TypedSpecPivot.typedColumns base)
  (familyValid : ∀ r, Allowed policy r → WitnessValid pivot g base layout words tower terminal r.publicInput (family r.note))
  (allocation : ∀ r, Allowed policy r → PTOP.ComposeCheckZero.allocation_total_added allocateWeights allocateEvaluation)
  (initial simInitial : WalletStore) (cost : Request → CallCost) (charges : Request → CallCharges)

variable (D : Finset Bytes)
    (cover : attemptAddressCarrier pivot g base words tower ext terminal queryPoint foldPoint ⊆ D)

set_option hygiene false in
local notation "RP" => ManySpend.PublicProvider.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

set_option hygiene false in
local notation "RPL" => ManySpend.Rpl.provider pivot g base words layout tower ext terminal queryPoint foldPoint
    earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
    family policy familyTyped familyValid allocation initial simInitial cost charges

set_option hygiene false in
local notation "Seed" => ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- Main whole-call SWAP theorem: off `SwapBad`, `RP` on `u` and `RP_L` on
`callSwap u` produce the exact same reply, next simulator store, effective
oracle, and `Free` set (`SwapClose`). -/
theorem swapClose_off_bad_raw (exposed : Wire → List Bytes)
    (outside : Bytes → State)
    (i : Nat) (c : Unit) (r : Request) (x : AspisRR.Public) (ss : WalletStore)
    (s : OracleState Bytes State) (H : ↥D → State) (seed : Seed)
    (hGood : ¬ SwapBad pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 variant available D x ss s
      (callAnchor D outside s x.pubBytes H) seed) :
    let u : (Bytes → State) × (Seed × Seed) := (extendTable D outside H, (seed, seed))
    let v := callSwap pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 D cover (adapterView variant available x ss) outside s x.pubBytes u
    let r1 := (simPhaseCall (RP exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s
    let r2 := (simPhaseCall (RPL exposed) i c r x ss v.2.1 v.2.2).runFrom v.1 s
    r1.result = r2.result ∧
    ∀ q, effective r1.final.patches u.1 q = effective r2.final.patches v.1 q ∧
      ((findReader r1.final.reads q = none ∧ findPatch r1.final.patches q = none) ↔
       (findReader r2.final.reads q = none ∧ findPatch r2.final.patches q = none)) := by
  intro u v
  let dig := callAnchor D outside s x.pubBytes H
  let s0 : OracleState Bytes State := { s with reads := (x.pubBytes, .simulator i .code) :: s.reads }
  let blocked := callBlocked D s x.pubBytes
  have hPack : v =
      let m := selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 D blocked cover (adapterView variant available x ss)
        seed.simCoins (callAnchor D outside s x.pubBytes) (H, seed.publicTape)
      let s' : Seed := { seed with publicTape := m.2 }
      (extendTable D outside m.1, (s', s')) := by
    dsimp only [v, callSwap, u]
    rw [globalCallSwap_pack]
    rfl
  cases hObs : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 (adapterView variant available x ss)
      seed.simCoins dig id seed.publicTape with
  | inl err =>
    have hSel : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 (adapterView variant available x ss) seed.simCoins
        (callAnchor D outside s x.pubBytes H) seed.publicTape = none :=
      selectedIndex_none_of_not_pub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun j pub replay heq => by rw [hObs] at heq; cases heq)
    have hvEq : v = u := by
      rw [hPack]
      simp only [selectedTapeSwap, choiceTapeSwap, hSel, Option.elim]
      rfl
    rw [hvEq]
    have hCode : adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss seed.simCoins seed.publicTape dig =
        .done (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig) := by
      unfold adapterProgram
      dsimp only
      rw [hObs]
    have hRun : (simPhaseCall (RPL exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s =
        (simPhaseCall (RP exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s := by
      change (PTrace.mark (.samplerStarts i) (PTrace.mark (.codeStarts i)
        (PTrace.read (.simulator i .code) x.pubBytes fun d =>
          (plift (.simulator i .code) (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 serialize variant available x ss seed.simCoins seed.publicTape d)).bind
            fun w => PTrace.program i w.1.2 (PTrace.done (w.1.1, w.2))))).runFrom u.1 s = _
      dsimp only [PTrace.runFrom]
      have hdig : effective s.patches u.1 x.pubBytes = dig := rfl
      rw [hdig, hCode]
      rfl
    exact ⟨congrArg PRun.result hRun |>.symm, by rw [hRun]; exact fun _ => ⟨rfl, Iff.rfl⟩⟩
  | inr opt =>
    cases opt with
    | none =>
      have hSel : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 (adapterView variant available x ss) seed.simCoins
          (callAnchor D outside s x.pubBytes H) seed.publicTape = none :=
        selectedIndex_none_of_not_pub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun j pub replay heq => by rw [hObs] at heq; cases heq)
      have hvEq : v = u := by
        rw [hPack]
        simp only [selectedTapeSwap, choiceTapeSwap, hSel, Option.elim]
        rfl
      rw [hvEq]
      have hCode : adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 serialize variant available x ss seed.simCoins seed.publicTape dig =
          .done (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig) := by
        unfold adapterProgram
        dsimp only
        rw [hObs]
      have hRun : (simPhaseCall (RPL exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s =
          (simPhaseCall (RP exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s := by
        change (PTrace.mark (.samplerStarts i) (PTrace.mark (.codeStarts i)
          (PTrace.read (.simulator i .code) x.pubBytes fun d =>
            (plift (.simulator i .code) (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 serialize variant available x ss seed.simCoins seed.publicTape d)).bind
              fun w => PTrace.program i w.1.2 (PTrace.done (w.1.1, w.2))))).runFrom u.1 s = _
        dsimp only [PTrace.runFrom]
        have hdig : effective s.patches u.1 x.pubBytes = dig := rfl
        rw [hdig, hCode]
        rfl
      exact ⟨congrArg PRun.result hRun |>.symm, by rw [hRun]; exact fun _ => ⟨rfl, Iff.rfl⟩⟩
    | some triple =>
      obtain ⟨j, pub, replay⟩ := triple
      have hSel : selectedIndex pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 (adapterView variant available x ss) seed.simCoins
          (callAnchor D outside s x.pubBytes H) seed.publicTape = some j :=
        selectedIndex_some_of_pub _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j pub replay hObs
      let m := fixedAttemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
        D blocked cover j H seed.publicTape
      have hvEq : v = (extendTable D outside m.1, ({ seed with publicTape := m.2 }, { seed with publicTape := m.2 })) := by
        rw [hPack]
        simp only [selectedTapeSwap, choiceTapeSwap, hSel, Option.elim, m]
      have hDigV : effective s.patches v.1 x.pubBytes = dig := by
        rw [hvEq]
        exact fixedAttemptSwap_callAnchor pivot g base words layout tower ext terminal queryPoint foldPoint
          D cover outside s x.pubBytes j H seed.publicTape
      let tc := publicTCReader (seed.publicTape j).tc
      let qs := (decodePublic40 tc).queries
      let C := publicTRPositions qs
      let old := finiteReader C (seed.publicTape j).tr
      let nonTree := transcriptLogX x pub tc ++
        headReadsX x (variant x) dig (publicCoins seed.simCoins j.val).1 old ++ topPatches old
      have hDistinct : ((List.dedup (treeTasks pub)).map (fun a => a.address old)).Nodup := by
        by_contra h
        exact hGood ⟨j, pub, replay, hObs, Or.inl h⟩
      have hFresh : ∀ a ∈ treeTasks pub, a.address old ∉ blocked.image Subtype.val := by
        intro a ha hmem
        exact hGood ⟨j, pub, replay, hObs, Or.inr (Or.inl ⟨a, ha, hmem⟩)⟩
      have hDisj : ∀ a ∈ treeTasks pub, a.address old ∉ nonTree.map Prod.fst := by
        intro a ha hmem
        exact hGood ⟨j, pub, replay, hObs, Or.inr (Or.inr (Or.inl ⟨a, ha, hmem⟩))⟩
      have hHeadTop : ∀ e ∈ headReadsX x (variant x) dig (publicCoins seed.simCoins j.val).1 old,
          e.1 ∉ (topPatches old).map Prod.fst := by
        intro e he hmem
        exact hGood ⟨j, pub, replay, hObs, Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, hmem⟩)))⟩
      have hTopNodup : ((topPatches old).map Prod.fst).Nodup := by
        by_contra h
        exact hGood ⟨j, pub, replay, hObs, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
      -- Relate pub and replay to pubOf50 and replayLogX
      have hAtt := attemptDraw_of_callDraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j pub replay hObs
      have hAtt' := hAtt
      unfold attemptDraw at hAtt'
      obtain ⟨y, hys, hy⟩ := render_published_sampled _ _ _ _ _ _ _ (pub, replay) hAtt'
      have hyEq := attemptSample_fields pivot g base words layout tower ext terminal queryPoint foldPoint
        (seed.publicTape j) y hys
      rw [hyEq] at hy
      let full := seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
        (seed.publicTape j).tc (seed.publicTape j).fields
      have hpub : pub = pubOf50 g (canonicalRep22 base words tower) ext qs old full := by
        have hp := congrArg Prod.fst hy
        dsimp only [publicPublication, publicPublish, id] at hp
        exact hp
      have hrep : replay = replayLogX x pub (variant x) dig (publicCoins seed.simCoins j.val).1 tc old := by
        have hr := congrArg Prod.snd hy
        dsimp only [publicPublication, publicPublish, adapterView, id] at hr
        rw [hpub]
        exact hr
      -- Swapped attempt j also publishes pub' = pubOf50 ... old' full
      obtain ⟨pub', replay', hObsV⟩ := fixedAttemptSwap_callDraw_pub _ _ _ _ _ _ _ _ _ _ _ _ _
        D cover (adapterView variant available x ss) seed.simCoins dig blocked H seed.publicTape j pub replay hObs
      have hAttV := attemptDraw_of_callDraw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j pub' replay' hObsV
      have hMj : m.2 j = (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover H (seed.publicTape j)).2 := by
        simp only [m, fixedAttemptSwap, ManySpend.RplTape.liftOne, replaceSeed_at]
      have hM1 : m.1 = (attemptSwap pivot g base words layout tower ext terminal queryPoint foldPoint
          D blocked cover H (seed.publicTape j)).1 := by
        simp only [m, fixedAttemptSwap, ManySpend.RplTape.liftOne]
      have htcV : (m.2 j).tc = (seed.publicTape j).tc := by
        rw [hMj]; exact attemptSwap_tc _ _ _ _ _ _ _ _ _ _ D blocked cover H (seed.publicTape j)
      let t0 : FiniteTable D C := Sum.elim H (seed.publicTape j).tr
      let tSwap : FiniteTable D C := attemptTableMove pivot g base words layout tower ext terminal queryPoint foldPoint
        D blocked cover (seed.publicTape j).tc (seed.publicTape j).joint (seed.publicTape j).fields t0
      have hM1_eq : m.1 = oraclePart tSwap := by
        rw [hM1]; rfl
      have hTrV : finiteReader (publicTRPositions (decodePublic40 (publicTCReader (m.2 j).tc)).queries) (m.2 j).tr =
          finiteReader C (seedPart tSwap) := by
        rw [hMj]; rfl
      have hpub' : pub' = pubOf50 g (canonicalRep22 base words tower) ext qs
          (finiteReader C (seedPart tSwap)) full := by
        have hAttV' := hAttV
        unfold attemptDraw at hAttV'
        obtain ⟨y', hys', hy'⟩ := render_published_sampled _ _ _ _ _ _ _ (pub', replay') hAttV'
        have hyEq' := attemptSample_fields pivot g base words layout tower ext terminal queryPoint foldPoint
          (m.2 j) y' hys'
        rw [hyEq'] at hy'
        have hp' := congrArg Prod.fst hy'
        dsimp only [publicPublication, publicPublish, id] at hp'
        rw [hp', hMj]
        rfl
      -- Bounds, coherence, triangularity, carrier cover
      have hqsBnd : ∀ k, qs.getD k 0 < 2^18 := fun k => decoded_query_bounds tc k
      have hBnd0 : OpeningPositionsBounded (pubOf50 g (canonicalRep22 base words tower) ext qs old full) :=
        pubOf_positions_bounded g base words tower ext qs old full (fun i0 : Fin 22 => hqsBnd i0.val)
      have hBnd : OpeningPositionsBounded pub := hpub ▸ hBnd0
      have hCoh : TargetCoherent (treeTasks pub) :=
        treeTasks_targetCoherent pub hBnd
          (hpub ▸ sampled_pub_leaves_coherent pivot g base words tower ext terminal queryPoint foldPoint
            tc old (seed.publicTape j).fields)
      have hOrd : Triangular Task.target taskAddress (treeTasks pub) :=
        treeTasks_triangular pub hBnd
      have hCov0 : taskAddressCarrier C (treeTasks (pubOf50 g (canonicalRep22 base words tower) ext qs old full)).dedup ⊆ D :=
        (generatedAddressCarrier_cover g (canonicalRep22 base words tower) ext qs full (seedPart t0)).trans
          ((attemptAddressCarrier_cover pivot g base words tower ext terminal queryPoint foldPoint
            (seed.publicTape j).tc (seed.publicTape j).fields).trans cover)
      have hTasksEq : treeTasks pub' = treeTasks pub := by
        rw [hpub', hpub]
        exact generatedSwap_keeps_tasks g (canonicalRep22 base words tower) ext qs full D blocked t0
          hCov0 hBnd0
      have hTargets : ∀ a ∈ treeTasks pub, a.target ∈ C := by
        intro a ha
        rw [hpub] at ha
        exact generated_targets g (canonicalRep22 base words tower) ext qs old full a (List.mem_dedup.mpr ha)
      have hCovTasks : ∀ a ∈ treeTasks pub, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D := by
        intro a ha tr
        have hmem : taskAddress a (finiteSeed C tr) ∈ taskAddressCarrier C (treeTasks pub).dedup :=
          taskAddressCarrier_cover C (treeTasks pub).dedup a (List.mem_dedup.mpr ha) tr
        rw [hpub] at hmem
        exact hCov0 hmem
      have hTswapEq : tSwap = finiteTaskSwap D C blocked (treeTasks pub).dedup
          (fun a ha => hTargets a (List.mem_dedup.mp ha))
          (fun a ha => hCovTasks a (List.mem_dedup.mp ha)) t0 := by
        have hcongr : ∀ {ts1 ts2 : List Task} (_ : ts1 = ts2)
            (tg1 : ∀ a ∈ ts1, a.target ∈ C) (cov1 : ∀ a ∈ ts1, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
            (tg2 : ∀ a ∈ ts2, a.target ∈ C) (cov2 : ∀ a ∈ ts2, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D),
            finiteTaskSwap D C blocked ts1 tg1 cov1 t0 = finiteTaskSwap D C blocked ts2 tg2 cov2 t0 := by
          intro ts1 ts2 heq _ _ _ _
          subst heq; rfl
        unfold tSwap attemptTableMove adaptiveGeneratedSwap generatedSwap
        exact hcongr (congrArg (fun p => (treeTasks p).dedup) hpub.symm) _ _ _ _
      -- Effective readback on effective s.patches v.1
      have hReadback : evalProgram (effective s.patches v.1)
          (readTasks (treeTasks pub') (finiteReader (publicTRPositions (decodePublic40 (publicTCReader (m.2 j).tc)).queries) (m.2 j).tr)) =
          old := by
        rw [hTasksEq, hTrV, hvEq, hM1_eq]
        dsimp only
        rw [hTswapEq]
        exact finiteTaskSwap_readTasks_effective D C blocked (treeTasks pub) hTargets hCovTasks
          outside s (fun q b owner h => callBlocked_patch D s x.pubBytes q b owner h)
          t0 hOrd hCoh hDistinct hFresh
      -- Publication restoration
      have hPubRest : replacePublication old pub' = pub := by
        rw [hpub', hpub]
        apply replacePublication_pubOf g (canonicalRep22 base words tower) ext qs old
        · intro u0
          exact generatedSwap_keeps_root g (canonicalRep22 base words tower) ext qs old full D blocked
            hCov0 hBnd0 t0 u0
        · intro i0
          refine ⟨?_, ?_, ?_⟩
          · exact generatedSwap_keeps_salt g (canonicalRep22 base words tower) ext qs old full D blocked
              hCov0 hBnd0 t0 0 (qs.getD i0.val 0) (hqsBnd i0.val)
          · exact generatedSwap_keeps_salt g (canonicalRep22 base words tower) ext qs old full D blocked
              hCov0 hBnd0 t0 1 (qs.getD i0.val 0) (hqsBnd i0.val)
          · exact generatedSwap_keeps_salt g (canonicalRep22 base words tower) ext qs old full D blocked
              hCov0 hBnd0 t0 2 (qs.getD i0.val 0 / 4) (lt_of_le_of_lt (Nat.div_le_self _ _) (hqsBnd i0.val))
      -- Adapter readback for RPL
      have hAdapRPL := adapterProgram_readback pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss seed.simCoins m.2 dig
        j pub' pub replay' (effective s.patches v.1) old hObsV hReadback hPubRest
      rw [htcV] at hAdapRPL
      -- Next store equality
      have hStoreEq : (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins m.2 dig).2 =
          (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig).2 := by
        have hs := selectedTapeSwap_adapterStore pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 D cover serialize variant available x ss seed.simCoins outside s H seed.publicTape
        dsimp only at hs
        have hmEq : selectedTapeSwap pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 D blocked cover (adapterView variant available x ss) seed.simCoins
            (callAnchor D outside s x.pubBytes) (H, seed.publicTape) = m := by
          simp only [selectedTapeSwap, choiceTapeSwap, hSel, Option.elim, m]
        rw [hmEq] at hs
        have hAnc : callAnchor D outside s x.pubBytes m.1 = dig :=
          fixedAttemptSwap_callAnchor pivot g base words layout tower ext terminal queryPoint foldPoint
            D cover outside s x.pubBytes j H seed.publicTape
        rw [hAnc] at hs
        exact hs
      -- Compute runFrom for RP and RPL
      have hRunRP_res : ((simPhaseCall (RP exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s).result =
          (some (ManySpend2.AspisPublication.wire serialize x pub (publicCoins seed.simCoins j.val).1),
           (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
             earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig).2) := by
        let res := adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig
        change (res.1.1, res.2) = _
        dsimp only [res, adapterResult, wireReply]
        rw [hObs]
      have hRunRP_fin : ((simPhaseCall (RP exposed) i c r x ss u.2.1 u.2.2).runFrom u.1 s).final =
          (install i replay s0).1 := by
        change (install i (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
            earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig).1.2 s0).1 = _
        dsimp only [adapterResult, outputReads62]
        rw [hObs]
      let pAdap := adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 serialize variant available x ss seed.simCoins m.2 dig
      have hLift := runFrom_plift_full (Pub := AspisRR.Public) (Req := Request) (PubOut := Wire) (Ctx := Unit)
        v.1 (.simulator i .code) pAdap s0
      have hBind := runFrom_bind_result_final v.1
        (plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
          (.simulator i .code) pAdap)
        (fun w => .program i w.1.2 (.done (w.1.1, w.2))) s0
      have hRunRPL_res : ((simPhaseCall (RPL exposed) i c r x ss v.2.1 v.2.2).runFrom v.1 s).result =
          (some (ManySpend2.AspisPublication.wire serialize x pub (publicCoins seed.simCoins j.val).1),
           (adapterResult pivot g base words layout tower ext terminal queryPoint foldPoint
             earlyGuard traceGuard guard4 variant available serialize x ss seed.simCoins seed.publicTape dig).2) := by
        have hstep : ((simPhaseCall (RPL exposed) i c r x ss v.2.1 v.2.2).runFrom v.1 s).result =
            (((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) pAdap).bind fun w => .program i w.1.2 (.done (w.1.1, w.2))).runFrom v.1 s0).result := by
          change (((plift (.simulator i .code)
            (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
              earlyGuard traceGuard guard4 serialize variant available x ss v.2.1.simCoins v.2.1.publicTape
              (effective s.patches v.1 x.pubBytes))).bind
            fun w => .program i w.1.2 (.done (w.1.1, w.2))).runFrom v.1 s0).result = _
          rw [hDigV, hvEq]
        rw [hstep, hBind.1]
        dsimp only [PTrace.runFrom]
        rw [hLift.1]
        change (evalProgram (effective s.patches v.1) pAdap |>.1.1,
                evalProgram (effective s.patches v.1) pAdap |>.2) = _
        rw [hAdapRPL, hStoreEq]
      constructor
      · rw [hRunRP_res, hRunRPL_res]
      · -- ViewEq!
        have hRunRPL_fin : ((simPhaseCall (RPL exposed) i c r x ss v.2.1 v.2.2).runFrom v.1 s).final =
            (install i nonTree ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
              (.simulator i .code) pAdap).runFrom v.1 s0).final).1 := by
          have hstep : ((simPhaseCall (RPL exposed) i c r x ss v.2.1 v.2.2).runFrom v.1 s).final =
              (((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
                (.simulator i .code) pAdap).bind fun w => .program i w.1.2 (.done (w.1.1, w.2))).runFrom v.1 s0).final := by
            change (((plift (.simulator i .code)
              (adapterProgram pivot g base words layout tower ext terminal queryPoint foldPoint
                earlyGuard traceGuard guard4 serialize variant available x ss v.2.1.simCoins v.2.1.publicTape
                (effective s.patches v.1 x.pubBytes))).bind
              fun w => .program i w.1.2 (.done (w.1.1, w.2))).runFrom v.1 s0).final = _
            rw [hDigV, hvEq]
          rw [hstep, hBind.2]
          dsimp only [PTrace.runFrom]
          rw [hLift.1]
          change (install i (evalProgram (effective s.patches v.1) pAdap).1.2 _).1 = _
          rw [hAdapRPL]
        rw [hRunRP_fin, hRunRPL_fin]
        let swapped := (treeTasks pub).map (fun a => a.address old)
        -- Trace queries of pAdap = swapped
        have hQueries : traceQueries (effective s.patches v.1) pAdap = swapped := by
          dsimp only [pAdap, adapterProgram]
          rw [hObsV, traceQueries_bind]
          simp only [traceQueries, List.append_nil]
          rw [hTasksEq, hTrV]
          have hUnique : ((treeTasks pub).dedup.map Task.target).Nodup := by
            apply (List.nodup_map_iff_inj_on (List.nodup_dedup (treeTasks pub))).2
            intro a ha b hb heq
            exact hCoh a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb) heq
          have hAns : ∀ a ∈ treeTasks pub,
              effective s.patches v.1 (taskAddress a (finiteSeed C (seedPart t0))) =
                finiteSeed C (seedPart t0) a.target := by
            intro a ha
            have hp : findPatch s.patches (taskAddress a (finiteSeed C (seedPart t0))) = none := by
              apply (patch_none s.patches _).mpr
              rintro ⟨q', b', owner'⟩ hz heq
              dsimp only at heq
              subst q'
              exact hFresh a ha (Finset.mem_image.mpr
                ⟨⟨_, hCovTasks a ha (seedPart t0)⟩, callBlocked_patch D s x.pubBytes _ b' owner' hz, rfl⟩)
            simp only [effective, hp, hvEq, hM1_eq]
            rw [hTswapEq]
            exact finiteTaskSwap_install D C blocked (treeTasks pub).dedup
              (fun a' ha' => hTargets a' (List.mem_dedup.mp ha'))
              (fun a' ha' => hCovTasks a' (List.mem_dedup.mp ha')) outside t0
              (hOrd.sublist (List.dedup_sublist (treeTasks pub))) hUnique hDistinct
              (fun a' ha' => hFresh a' (List.mem_dedup.mp ha')) a (List.mem_dedup.mpr ha)
          have hOutSeed : ∀ c, c ∉ (treeTasks pub).map Task.target →
              finiteSeed C (seedPart tSwap) c = finiteSeed C (seedPart t0) c := by
            intro c hc
            rw [hTswapEq]
            exact finiteTaskSwap_outside D C blocked (treeTasks pub).dedup
              (fun a' ha' => hTargets a' (List.mem_dedup.mp ha'))
              (fun a' ha' => hCovTasks a' (List.mem_dedup.mp ha')) t0 c
              (fun hm => hc (by
                obtain ⟨a', ha', heq⟩ := List.mem_map.mp hm
                exact List.mem_map.mpr ⟨a', List.mem_dedup.mp ha', heq⟩))
          have hCur : finiteReader C (seedPart tSwap) = curryReader (finiteSeed C (seedPart tSwap)) := rfl
          rw [hCur]
          exact traceQueries_readTasks (effective s.patches v.1) (treeTasks pub)
            (finiteSeed C (seedPart tSwap)) (finiteSeed C (seedPart t0)) hOrd hOutSeed hAns
        -- Apply viewEq_install_vs_read_install!
        have hDecomp := replay_tree_entries g (canonicalRep22 base words tower) ext x qs old
          (seedFieldsFull pivot g base words tower ext terminal queryPoint foldPoint
            (seed.publicTape j).tc (seed.publicTape j).fields) tc hqsBnd
        rw [← hpub] at hDecomp
        obtain ⟨hDecomp1, hDecomp2, hDecomp3⟩ := hDecomp
        have hUnique : ((treeTasks pub).dedup.map Task.target).Nodup := by
          apply (List.nodup_map_iff_inj_on (List.nodup_dedup (treeTasks pub))).2
          intro a ha b hb heq
          exact hCoh a (List.mem_dedup.mp ha) b (List.mem_dedup.mp hb) heq
        have hInstall : ∀ a ∈ treeTasks pub, v.1 (a.address old) = old a.target.1 a.target.2 := by
          intro a ha
          rw [hvEq, hM1_eq]
          dsimp only
          rw [hTswapEq]
          exact finiteTaskSwap_install D C blocked (treeTasks pub).dedup
            (fun a' ha' => hTargets a' (List.mem_dedup.mp ha'))
            (fun a' ha' => hCovTasks a' (List.mem_dedup.mp ha')) outside t0
            (hOrd.sublist (List.dedup_sublist (treeTasks pub))) hUnique hDistinct
            (fun a' ha' => hFresh a' (List.mem_dedup.mp ha')) a (List.mem_dedup.mpr ha)
        apply viewEq_install_vs_read_install i s0
          ((plift (Public := AspisRR.Public) (Request := Request) (Publication := Wire) (Ctx := Unit)
            (.simulator i .code) pAdap).runFrom v.1 s0).final
          u.1 v.1 swapped replay nonTree
        · exact hLift.2.1
        · intro q
          rw [hLift.2.2 q]
          change findReader s0.reads q = none ∧ q ∉ traceQueries (effective s.patches v.1) pAdap ↔ _
          rw [hQueries]
        · intro q hq
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
          have hmemD : a.address old ∈ D := hCovTasks a ha (seedPart t0)
          constructor
          · simp only [s0, findReader]
            have hneX : x.pubBytes ≠ a.address old := by
              intro heq
              apply hFresh a ha
              refine Finset.mem_image.mpr ⟨⟨a.address old, hmemD⟩, ?_, rfl⟩
              have hxD : x.pubBytes ∈ D := heq.symm ▸ hmemD
              have hanc := callBlocked_anchor D s x.pubBytes hxD
              convert hanc using 1
              exact Subtype.ext heq.symm
            rw [if_neg hneX]
            apply (reader_none s.reads _).mpr
            rintro ⟨q', o'⟩ hz heq
            dsimp only at heq
            subst q'
            exact hFresh a ha (Finset.mem_image.mpr ⟨⟨_, hmemD⟩, callBlocked_read D s x.pubBytes _ o' hz, rfl⟩)
          · apply (patch_none s.patches _).mpr
            rintro ⟨q', b', owner'⟩ hz heq
            dsimp only at heq
            subst q'
            exact hFresh a ha (Finset.mem_image.mpr ⟨⟨_, hmemD⟩, callBlocked_patch D s x.pubBytes _ b' owner' hz, rfl⟩)
        · intro q hq
          rw [hvEq, hM1_eq]
          dsimp only
          rw [hTswapEq]
          exact finiteTaskSwap_oracle_outside D C blocked (treeTasks pub).dedup
            (fun a' ha' => hTargets a' (List.mem_dedup.mp ha'))
            (fun a' ha' => hCovTasks a' (List.mem_dedup.mp ha')) outside t0
            (hOrd.sublist (List.dedup_sublist (treeTasks pub))) q
            (fun hm => hq (by
              obtain ⟨a', ha', heq⟩ := List.mem_map.mp hm
              exact List.mem_map.mpr ⟨a', List.mem_dedup.mp ha', heq⟩))
        · intro q
          rw [hrep]
          simp only [replayLogX, nonTree, List.map_append, List.mem_append]
          constructor
          · rintro (((ht | hl) | hf) | hh)
            · exact Or.inr (Or.inl (Or.inl ht))
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
              rcases hDecomp1 e (List.mem_append_left _ he) with ⟨a, ha, rfl⟩ | htop
              · exact Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)
              · exact Or.inr (Or.inr (List.mem_map.mpr ⟨e, htop, rfl⟩))
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
              rcases hDecomp1 e (List.mem_append_right _ he) with ⟨a, ha, rfl⟩ | htop
              · exact Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩)
              · exact Or.inr (Or.inr (List.mem_map.mpr ⟨e, htop, rfl⟩))
            · exact Or.inr (Or.inl (Or.inr hh))
          · rintro (hsw | ((ht | hh) | htop))
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hsw
              rcases List.mem_append.mp (hDecomp2 a ha) with hl | hf
              · exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨_, hl, rfl⟩)))
              · exact Or.inl (Or.inr (List.mem_map.mpr ⟨_, hf, rfl⟩))
            · exact Or.inl (Or.inl (Or.inl ht))
            · exact Or.inr hh
            · obtain ⟨e, he, rfl⟩ := List.mem_map.mp htop
              exact Or.inl (Or.inr (List.mem_map.mpr ⟨e, hDecomp3 e he, rfl⟩))
        · intro q hq e he hqe
          obtain ⟨a0, ha0, rfl⟩ := List.mem_map.mp hq
          rw [hrep] at he
          simp only [replayLogX, List.mem_append] at he
          rcases he with ((ht | hl) | hf) | hh
          · exfalso
            exact hDisj a0 ha0 (by
              simp only [nonTree, List.map_append, List.mem_append]
              exact Or.inl (Or.inl (List.mem_map.mpr ⟨e, ht, hqe⟩)))
          · rcases hDecomp1 e (List.mem_append_left _ hl) with ⟨a, ha, rfl⟩ | htop
            · dsimp only at hqe
              rw [← hqe, hInstall a ha]
            · exfalso
              exact hDisj a0 ha0 (by
                simp only [nonTree, List.map_append, List.mem_append]
                exact Or.inr (List.mem_map.mpr ⟨e, htop, hqe⟩))
          · rcases hDecomp1 e (List.mem_append_right _ hf) with ⟨a, ha, rfl⟩ | htop
            · dsimp only at hqe
              rw [← hqe, hInstall a ha]
            · exfalso
              exact hDisj a0 ha0 (by
                simp only [nonTree, List.map_append, List.mem_append]
                exact Or.inr (List.mem_map.mpr ⟨e, htop, hqe⟩))
          · exfalso
            exact hDisj a0 ha0 (by
              simp only [nonTree, List.map_append, List.mem_append]
              exact Or.inl (Or.inr (List.mem_map.mpr ⟨e, hh, hqe⟩)))
        · intro q hq
          rw [hrep]
          simp only [replayLogX, nonTree, find?_append_eq]
          cases htr : (transcriptLogX x pub tc).find? (fun e => decide (e.1 = q)) with
          | some e => rfl
          | none =>
            have hLeafNone : (leafReads10 x ⟨pub, transcriptAnswersX tc⟩).find? (fun e => decide (e.1 = q)) = none := by
              apply find?_none_of_not_mem
              intro hm
              obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
              rcases hDecomp1 e (List.mem_append_left _ he) with ⟨a, ha, rfl⟩ | htop
              · exact hq (List.mem_map.mpr ⟨a, ha, rfl⟩)
              · -- leafReads10 entries are never in topPatches, or actually even simpler:
                -- leafReads10 entries are all in leafTasks ⊆ treeTasks!
                have hleafOnly : ∀ e ∈ leafReads10 x ⟨pub, transcriptAnswersX tc⟩,
                    ∃ a ∈ treeTasks pub, e.1 = a.address old := by
                  intro e' he'
                  simp only [leafReads10, List.mem_map] at he'
                  obtain ⟨l, hl, rfl⟩ := he'
                  simp only [openedLeaves10, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
                  obtain ⟨q', hq', hl⟩ := hl
                  have mkL : ∀ t : Fin 3, (opening q' t).leaf = l →
                      ∃ a ∈ treeTasks pub, AspisRR.Repaired.frameAddress x (.leaf l.tag l.payload l.salt) = a.address old := by
                    intro t ht
                    refine ⟨.leaf (treeSlot t 0 (opening q' t).position) (opening q' t).leaf.tag
                        (opening q' t).leaf.payload (opening q' t).leaf.salt, ?_, (by rw [← ht]; rfl)⟩
                    unfold treeTasks
                    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨q', hq', List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩)
                  rcases hl with rfl | rfl | rfl
                  · exact mkL 0 rfl
                  · exact mkL 1 rfl
                  · exact mkL 2 rfl
                obtain ⟨a, ha, heq⟩ := hleafOnly e he
                exact hq (List.mem_map.mpr ⟨a, ha, heq.symm⟩)
            rw [hLeafNone]
            have hForTop : ((forestReadsX x old pub).find? (fun e => decide (e.1 = q))).map Prod.snd =
                ((topPatches old).find? (fun e => decide (e.1 = q))).map Prod.snd := by
              apply find?_eq_of_subset_nodup _ _ q
              · intro e he hqe
                rcases hDecomp1 e (List.mem_append_right _ he) with ⟨a, ha, rfl⟩ | htop
                · exact absurd (List.mem_map.mpr ⟨a, ha, hqe⟩) hq
                · exact htop
              · intro e he _
                exact hDecomp3 e he
              · exact hTopNodup
            cases hf : (forestReadsX x old pub).find? (fun e => decide (e.1 = q)) <;>
            cases ht : (topPatches old).find? (fun e => decide (e.1 = q)) <;>
            cases hh : (headReadsX x (variant x) dig (publicCoins seed.simCoins j.val).1 old).find? (fun e => decide (e.1 = q)) <;>
            simp [hf, ht, hh] at hForTop ⊢
            · exact hForTop
            · rename_i ef et eh
              have heh := List.mem_of_find?_eq_some hh
              have hqh := of_decide_eq_true (List.find?_some (p := fun e : Bytes × State => decide (e.1 = q)) hh)
              have het := List.mem_of_find?_eq_some ht
              have hqt := of_decide_eq_true (List.find?_some (p := fun e : Bytes × State => decide (e.1 = q)) ht)
              exact absurd (List.mem_map.mpr ⟨et, het, hqt.trans hqh.symm⟩) (hHeadTop eh heh)

end Simulator
end ManySpend.RplSwapClose
end
#print axioms ManySpend.RplSwapClose.swapClose_off_bad_raw
