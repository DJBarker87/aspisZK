import AspisRRSeam3ProviderA

/-! Real-provider (`ManySpend.Rpl.provider`) analysis for the adaptive B4 theorem:
Part B — `drawOfInd` prefix causality under `replaceSeed` and `Function.update`,
seam objects (`rplPriorReadsOf`, `rplEarlierPatchesOf`, `rplViewOf`, `rplDigOf`,
`rplPubInfo`, `rplSlotSys`), and discharge of `hCallsBelow`, `hPatchLen`, and `hPriorLen`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace AspisRR.Seam3.Provider

open Classical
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
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.RealCoupling AspisRR.RealSimSplit AspisRR.RealHidden AspisRR.RealSwap
open AspisRR.SplitA AspisRR.MergeA AspisRR.BlitzAll7 AspisRR.FixB.Swap
open AspisRR.Seam.Generic AspisRR.Seam2 AspisRR.Seam3.Generic
open ManySpend ManySpend.Rpl ManySpend.Rpl.B2c ManySpend.Rpl.Root ManySpend.Rpl.Root2 ManySpend.Rpl.Root3
open ManySpend.Rpl.B4 ManySpend.PublicSampler ManySpend.PublicProvider ManySpend.PublicCampaign

/-! ### 5. Real-provider seam objects and budget/prefix-causality proofs -/

section RplB4SeamB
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

abbrev DrawRpl :=
  HonestCall.Draw Unit Bytes State
    (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint)

abbrev EnvRpl :=
  HonestCall.Environment AspisRR.Public (ManySpend.Witness F) Wire Bytes State Unit
    (ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint)

abbrev CampRpl (F : Type) :=
  HonestCall.Campaign AspisRR.Public (ManySpend.Witness F) ManySpend.Request Wire Bytes State Unit

abbrev SRpl :=
  ManySpend.PublicProvider.S pivot g base words layout tower ext terminal queryPoint foldPoint

/-- Named provider-internal bridge on `callDraw` openings:
(1) at most 22 openings per publication (`pub.openings.length ≤ 22`, in fact `= 22` in the 22-query protocol),
(2) for each `qIdx < pub.openings.length`, `(opening pub.openings[qIdx] t).position` matches
    `queryPositions (decodePublic40 (publicTCReader (tape j).tc)).queries t` at `qIdx`, and
(3) `(opening pub.openings[qIdx] t).leaf.salt = (tape j).tr (rplLeafCoord (tape j).tc (t, qIdx))`. -/
def CallDrawOpeningsMatch : Prop :=
  ∀ v pc dig tape j pub replay,
    callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 v pc dig id tape = .inr (some (j, pub, replay)) →
    pub.openings.length ≤ 22 ∧
    ∀ (p : Fin pathsPerCall) (hpos : 0 < pub.openings.length),
      let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
      let qIdx : Nat := (p.val % 22) % pub.openings.length
      let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
      let qs := (decodePublic40 (publicTCReader (tape j).tc)).queries
      let q := qs.getD (p.val % 22) 0
      (p.val % 22 < pub.openings.length →
        o.position = (if t.val = 0 then q else if t.val = 1 then q else q / 4) ∧
        o.leaf.salt = (tape j).tr (rplLeafCoord (tape j).tc p)) ∧
      (∀ (p' : Fin pathsPerCall),
        let qIdx' := (p'.val % 22) % pub.openings.length
        let t' : Fin 3 := ⟨p'.val / 22, by have := p'.isLt; unfold pathsPerCall at this; omega⟩
        let o' := opening (pub.openings[qIdx']'(Nat.mod_lt _ hpos)) t'
        (t.val, o.position) ≠ (t'.val, o'.position) →
        rplLeafCoord (tape j).tc p ≠ rplLeafCoord (tape j).tc p' ∧
        o.leaf.salt = (tape j).tr (rplLeafCoord (tape j).tc p) ∧
        o'.leaf.salt = (tape j).tr (rplLeafCoord (tape j).tc p'))

/-- Named provider-internal bridge connecting `execute K (treeTasks pub) before` receipts to
`treeNodeAddr K pub before`: every node-shaped address (`node l r`) read during `execute K (treeTasks pub) before`
equals `treeNodeAddr K pub before (k + 1) t ((opening q t).position / 2^(k + 1))` for some
`q ∈ pub.openings`, `t : Fin 3`, `k : Fin levelsPerCall`.
FALSE for arbitrary publications (privacy lane, `not_executeReceiptsMatchTreeVal`, RplOpenExec.lean:53:
two openings at one position with different salts). Kept only because that counterexample names it.
Use `ExecuteReceiptsMatchTreeValOn`. -/
def ExecuteReceiptsMatchTreeVal : Prop :=
  ∀ (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication) (l r : State),
    (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
      (execute K (treeTasks pub) before).2.map Prod.snd →
    ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
      q ∈ pub.openings ∧
      AspisRR.BlitzB2cW2.node l r =
        treeNodeAddr K pub before (k.val + 1) t ((opening q t).position / 2 ^ (k.val + 1))

/-- The bridge for publications with positions below `2 ^ treeHeightX` and coherent leaves. Every
published `callDraw` satisfies both (`callDraw_bounded`, `callDraw_leaf_coherent`). Proved in the
privacy lane as `ManySpend.Rpl.Openings.rpl_executeReceiptsMatchTreeValValid` (RplOpenExec.lean:356). -/
def ExecuteReceiptsMatchTreeValOn : Prop :=
  ∀ (K : Bytes → State) (before : TreeReader) (pub : PVSim.Causal.Publication) (l r : State),
    (∀ t k, k ∈ positions pub t → k < 2 ^ treeHeightX) →
    LeafCoherent pub →
    (AspisRR.BlitzB2cW2.node l r, K (AspisRR.BlitzB2cW2.node l r)) ∈
      (execute K (treeTasks pub) before).2.map Prod.snd →
    ∃ (t : Fin 3) (q : PVSim.Causal.QueryOpening8) (k : Fin levelsPerCall),
      q ∈ pub.openings ∧
      AspisRR.BlitzB2cW2.node l r =
        treeNodeAddr K pub before (k.val + 1) t ((opening q t).position / 2 ^ (k.val + 1))

/-! #### 5a. Exact `drawOfInd` causality under `replaceSeed` and `Function.update` -/

theorem callPrefixRun_drawOfInd_replaceSeed
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (seed : SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    let d1 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      D calls rest table real (replaceSeed simRest owner seed)
    let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      D calls rest table real simRest
    callPrefixRun RPL Env () C owner.val d1 = callPrefixRun RPL Env () C owner.val d0 ∧
    callPrefixRawReads RPL Env () C owner.val d1 = callPrefixRawReads RPL Env () C owner.val d0 := by
  intro d1 d0
  have ht := pre_congr RPL RPL rfl Env d1 d0 rfl rfl owner.val (fun m hm => by
    have hseed : seedAt pivot g base words layout tower ext terminal queryPoint foldPoint
        rest.tailSeed (replaceSeed simRest owner seed) m =
      seedAt pivot g base words layout tower ext terminal queryPoint foldPoint
        rest.tailSeed simRest m := by
      unfold seedAt replaceSeed
      split_ifs with hlt heq
      · exfalso; exact hm (congrArg Fin.val heq)
      · rfl
      · rfl
    exact ⟨rfl, rfl, hseed, hseed⟩)
    C () (RPL).base.initial (RPL).base.simInitial 0 0 0
  have hor : d1.oracle = d0.oracle := rfl
  unfold callPrefixRun callPrefixRawReads
  rw [ht, hor]
  exact ⟨rfl, rfl⟩

theorem drawOfInd_update_oracle
    (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      D calls rest (Function.update table a w) real sim =
    { drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real sim with
      oracle := Function.update
        (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
          D calls rest table real sim).oracle a.1 w } := by
  unfold drawOfInd drawOf
  simp only
  congr 1
  funext q
  by_cases hqa : q = a.1
  · subst hqa
    simp [Function.update, a.2]
  · by_cases hqD : q ∈ D
    · have hne : (⟨q, hqD⟩ : ↥D) ≠ a := fun h => hqa (congrArg Subtype.val h)
      simp [Function.update, hqa, hqD, hne]
    · simp [Function.update, hqa, hqD]

theorem callPrefixRun_drawOfInd_update
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State) (a : ↥D) (w : State)
    (real sim : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (ha : a.1 ∉ callPrefixRawReads RPL Env () C owner.val
      (drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real sim)) :
    let d' := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      D calls rest (Function.update table a w) real sim
    let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      D calls rest table real sim
    callPrefixRun RPL Env () C owner.val d' = callPrefixRun RPL Env () C owner.val d ∧
    callPrefixRawReads RPL Env () C owner.val d' = callPrefixRawReads RPL Env () C owner.val d := by
  intro d' d
  have hupd := drawOfInd_update_oracle pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table a w real sim
  dsimp only [d']
  rw [hupd]
  exact callPrefixRun_oracle_agree_raw RPL Env () C owner.val d (Function.update d.oracle a.1 w)
    (fun q hq => by
      have hne : q ≠ a.1 := fun h => ha (h ▸ hq)
      simp [Function.update, hne])

/-! #### 5b. Seam objects: `rplPriorReadsOf`, `rplEarlierPatchesOf`, `rplViewOf`, `rplDigOf`, `rplSlotSys` -/

/-- Prior oracle read addresses before call `owner`'s tree tasks: all raw reads in `callPrefixRun`
plus, when call `owner` is reached and allowed, the call's own anchor address `x.pubBytes`
(which is independent of call `owner`'s simulator coins and already counted in `simJournal`'s read budget). -/
def rplPriorReadsOf
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    List Bytes :=
  let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table real simRest
  let z := callPrefixRun RPL Env () C owner.val d0
  let raw := callPrefixRawReads RPL Env () C owner.val d0
  match z.result with
  | .inl _ => raw
  | .inr h =>
    if @decide ((RPL).base.allowed h.c h.r) ((RPL).base.allowedDecidable h.c h.r) then
      ((RPL).base.publicOf d0.family h.c h.r).pubBytes :: raw
    else raw

def rplEarlierPatchesOf
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    List Bytes :=
  let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table real simRest
  (callPrefixRun RPL Env () C owner.val d0).final.patches.map Prod.fst

def rplViewOf
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (defaultView : PublicView)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    PublicView :=
  let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table real simRest
  match (callPrefixRun RPL Env () C owner.val d0).result with
  | .inl _ => defaultView
  | .inr h => adapterView variant available ((RPL).base.publicOf d0.family h.c h.r) h.ss

def rplDigOf
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State)
    (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    State :=
  let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table real simRest
  let z := callPrefixRun RPL Env () C owner.val d0
  match z.result with
  | .inl _ => 0
  | .inr h => effective z.final.patches d0.oracle ((RPL).base.publicOf d0.family h.c h.r).pubBytes

/-- Recursive child address from leaf `a0`, sibling oracle `sibFn`, and orientation `sideFn`:
satisfies `AdaptiveSound.hStepRec` definitionally (`rfl`). -/
def recChildAddr {D : Finset Bytes} (defaultState : State) (table : ↥D → State)
    (a0 : Bytes) (sibFn : Fin levelsPerCall → State) (sideFn : Fin levelsPerCall → Bool) :
    (k : Nat) → k < levelsPerCall → Bytes
  | 0, _ => a0
  | k + 1, hk =>
      let prev := recChildAddr defaultState table a0 sibFn sideFn k (by omega)
      let w := tableLookup defaultState table prev
      if sideFn ⟨k, by omega⟩
      then AspisRR.BlitzB2cW2.node w (sibFn ⟨k, by omega⟩)
      else AspisRR.BlitzB2cW2.node (sibFn ⟨k, by omega⟩) w

/-- Publishing metadata extracted from `callPrefixRun` and `callDraw` at `(owner, table, real, sim)`. -/
def rplPubInfo
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State)
    (real sim : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    Option (Fin PTOP.CallLawPivot.K × PVSim.Causal.Publication × List (Bytes × State) × TreeReader) :=
  let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table real sim
  let z := callPrefixRun RPL Env () C owner.val d
  match z.result with
  | .inl _ => none
  | .inr h =>
    if @decide ((RPL).base.allowed h.c h.r) ((RPL).base.allowedDecidable h.c h.r) then
      let x := (RPL).base.publicOf d.family h.c h.r
      let v := adapterView variant available x h.ss
      let seed := sim owner
      let dig := effective z.final.patches d.oracle x.pubBytes
      match callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 v seed.simCoins dig id seed.publicTape with
      | .inr (some (j, pub, replay)) =>
        if 0 < pub.openings.length then
          let before := finiteReader
            (publicTRPositions (decodePublic40 (publicTCReader (seed.publicTape j).tc)).queries)
            (seed.publicTape j).tr
          some (j, pub, replay, before)
        else none
      | _ => none
    else none

/-- Raw-oracle `CallSlotSystem D` for `ManySpend.Rpl.provider` at `(owner, real, sim)`.
- In the publishing branch, evaluates the 3×22 = 66 Merkle paths bottom-up under raw
  `tableLookup defaultState table`, with `slotId = Nat.pair t (Nat.pair h (pos / 2^h))`
  so shared tree nodes / duplicate query positions share `slotId` and are not counted as
  self-collisions.
- In the non-publishing branch (including unreached or disallowed calls), uses a single dummy
  leaf `a₀ = dummyAddr D priorSeen ∉ priorSeen` and shared `slotId = h.val` across all 66 paths
  (making `LevelPriorHit ... 0` and `LevelSelfColl ... 0` false while preserving every
  `AdaptiveSound` field). -/
def rplSlotSys
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat) (defaultState : State)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls)
    (real sim : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint) :
    CallSlotSystem D where
  priorReads table :=
    rplPriorReadsOf pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim
  earlierPatches table :=
    rplEarlierPatchesOf pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim
  slotId table p h :=
    match rplPubInfo pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim with
    | none => h.val
    | some (_, pub, _, _) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        Nat.pair t.val (Nat.pair h.val (o.position / 2 ^ h.val))
      else h.val
  sib table p h :=
    match rplPubInfo pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim with
    | none => 0
    | some (_, pub, _, before) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        treeVal (tableLookup defaultState table) pub before h.val t (sibIdx (o.position / 2 ^ h.val))
      else 0
  side table p h :=
    match rplPubInfo pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim with
    | none => true
    | some (_, pub, _, _) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        decide ((o.position / 2 ^ h.val) % 2 = 0)
      else true
  childAddr table p h :=
    let pr := rplPriorReadsOf pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim
    let ep := rplEarlierPatchesOf pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim
    match rplPubInfo pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim with
    | none =>
      recChildAddr defaultState table (dummyAddr D (pr ++ ep)) (fun _ => 0) (fun _ => true) h.val h.isLt
    | some (_, pub, _, before) =>
      if hpos : 0 < pub.openings.length then
        let t : Fin 3 := ⟨p.val / 22, by have := p.isLt; unfold pathsPerCall at this; omega⟩
        let qIdx := (p.val % 22) % pub.openings.length
        let o := opening (pub.openings[qIdx]'(Nat.mod_lt _ hpos)) t
        let a0 := AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt
        recChildAddr defaultState table a0
          (fun h' => treeVal (tableLookup defaultState table) pub before h'.val t (sibIdx (o.position / 2 ^ h'.val)))
          (fun h' => decide ((o.position / 2 ^ h'.val) % 2 = 0))
          h.val h.isLt
      else
        recChildAddr defaultState table (dummyAddr D (pr ++ ep)) (fun _ => 0) (fun _ => true) h.val h.isLt

/-! #### Shared extraction and recursion helpers -/

theorem rplPubInfo_extract
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (owner : Fin calls) (table : ↥D → State)
    (real sim : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (j : Fin PTOP.CallLawPivot.K) (pub : PVSim.Causal.Publication)
    (replay : List (Bytes × State)) (before : TreeReader)
    (hinfo : rplPubInfo pivot g base words layout tower ext terminal queryPoint foldPoint
      earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
      family policy familyTyped familyValid allocation initial simInitial cost charges exposed
      Env C D calls rest owner table real sim = some (j, pub, replay, before)) :
    let d := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
      D calls rest table real sim
    let z := callPrefixRun RPL Env () C owner.val d
    ∃ h,
      z.result = .inr h ∧
      @decide ((RPL).base.allowed h.c h.r) ((RPL).base.allowedDecidable h.c h.r) = true ∧
      callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4
        (adapterView variant available ((RPL).base.publicOf d.family h.c h.r) h.ss)
        (sim owner).simCoins
        (effective z.final.patches d.oracle ((RPL).base.publicOf d.family h.c h.r).pubBytes)
        id (sim owner).publicTape = .inr (some (j, pub, replay)) ∧
      0 < pub.openings.length ∧
      before = finiteReader
        (publicTRPositions (decodePublic40 (publicTCReader ((sim owner).publicTape j).tc)).queries)
        ((sim owner).publicTape j).tr := by
  unfold rplPubInfo at hinfo
  dsimp only at hinfo
  cases hres : (callPrefixRun RPL Env () C owner.val _).result with
  | inl _ => rw [hres] at hinfo; cases hinfo
  | inr h =>
    rw [hres] at hinfo
    cases hal : @decide ((RPL).base.allowed h.c h.r) ((RPL).base.allowedDecidable h.c h.r) with
    | false => simp only [hal, Bool.false_eq_true, ↓reduceIte] at hinfo; cases hinfo
    | true =>
      simp only [hal, ↓reduceIte] at hinfo
      cases hcd : callDraw pivot g base words layout tower ext terminal queryPoint foldPoint
          earlyGuard traceGuard guard4 _ _ _ _ _ with
      | inl _ => rw [hcd] at hinfo; cases hinfo
      | inr opt =>
        rw [hcd] at hinfo
        cases opt with
        | none => cases hinfo
        | some triple =>
          rcases triple with ⟨j', pub', replay'⟩
          dsimp only at hinfo
          split_ifs at hinfo with hpos
          simp only [Option.some.injEq, Prod.mk.injEq] at hinfo
          rcases hinfo with ⟨rfl, rfl, rfl, rfl⟩
          exact ⟨h, hres, hal, hcd, hpos, rfl⟩

theorem tableLookup_update {D : Finset Bytes} (defaultState : State)
    (table : ↥D → State) (a : ↥D) (w : State) :
    tableLookup defaultState (Function.update table a w) =
      Function.update (tableLookup defaultState table) a.1 w := by
  funext q
  by_cases hqa : q = a.1
  · subst hqa; unfold ManySpend.Rpl.B4.tableLookup; simp [Function.update, a.2]
  · by_cases hqD : q ∈ D
    · have hne : (⟨q, hqD⟩ : ↥D) ≠ a := fun h => hqa (congrArg Subtype.val h)
      unfold ManySpend.Rpl.B4.tableLookup; simp [Function.update, hqa, hqD, hne]
    · unfold ManySpend.Rpl.B4.tableLookup; simp [Function.update, hqa, hqD]

theorem recChildAddr_eq_treeNodeAddr {D : Finset Bytes} (defaultState : State)
    (table : ↥D → State) (pub : PVSim.Causal.Publication) (before : TreeReader)
    (hcoh : LeafCoherent pub) (t : Fin 3) (qElt : PVSim.Causal.QueryOpening8)
    (hq : qElt ∈ pub.openings) :
    let o := opening qElt t
    let a0 := AspisRR.Fixed.saltedLeafAddress o.leaf.tag o.leaf.payload o.leaf.salt
    ∀ (k : Nat) (hk : k < levelsPerCall),
      recChildAddr defaultState table a0
        (fun h' => treeVal (tableLookup defaultState table) pub before h'.val t (sibIdx (o.position / 2 ^ h'.val)))
        (fun h' => decide ((o.position / 2 ^ h'.val) % 2 = 0))
        k hk =
      treeNodeAddr (tableLookup defaultState table) pub before k t (o.position / 2 ^ k) := by
  intro o a0 k
  induction k with
  | zero =>
    intro _
    simp only [recChildAddr, treeNodeAddr, Nat.pow_zero, Nat.div_one]
    rw [pubLeafAddrAt_eq_of_coherent pub hcoh t qElt hq]
  | succ m ih =>
    intro hm1
    have hm : m < levelsPerCall := by omega
    simp only [recChildAddr, treeNodeAddr]
    rw [ih hm]
    rw [← treeVal_eq_lookup_treeNodeAddr (tableLookup defaultState table) pub before hcoh t qElt hq m]
    have hdiv : o.position / 2 ^ (m + 1) = (o.position / 2 ^ m) / 2 := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    by_cases hpar : (o.position / 2 ^ m) % 2 = 0
    · have h1 : 2 * ((o.position / 2 ^ m) / 2) = o.position / 2 ^ m := by omega
      have h2 : 2 * ((o.position / 2 ^ m) / 2) + 1 = sibIdx (o.position / 2 ^ m) := by
        unfold sibIdx; simp [hpar]; omega
      rw [if_pos (by simp [hpar]), h2, h1]
    · have h1 : 2 * ((o.position / 2 ^ m) / 2) = sibIdx (o.position / 2 ^ m) := by
        unfold sibIdx; simp [hpar]; omega
      have h2 : 2 * ((o.position / 2 ^ m) / 2) + 1 = o.position / 2 ^ m := by omega
      rw [if_neg (by simp [hpar]), h2, h1]

/-! #### 5c. Discharging `hCallsBelow`, `hPatchLen`, and `hPriorLen` -/

/-- Hypothesis 1 (`hCallsBelow`): TRUE for `rplCall` under `CallsBelow calls C`. -/
theorem rpl_hCallsBelow
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (calls : Nat) (hCalls : CallsBelow calls C) :
    ∀ d owner, ShownByD (simJournal RPL Env () C d) owner → owner < calls :=
  callsBelow_of_shownByD RPL Env () calls C hCalls

/-- Hypothesis 2 (`hPatchLen`, generic `P`): TRUE under `ProviderPatchCapBelow RPL calls P`. -/
theorem rpl_hPatchLen
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls P : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (hcap : AspisRR.FixC.Swap.ProviderPatchCapBelow RPL calls P) :
    ∀ (owner : Fin calls) (table : ↥D → State)
      (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint),
      (rplEarlierPatchesOf pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        Env C D calls rest owner table real simRest).length ≤ calls * P := by
  intro owner table real simRest
  unfold rplEarlierPatchesOf
  rw [List.length_map]
  exact (callPrefixRun_patches_length_le RPL Env () C calls owner.val P
    (Nat.le_of_lt owner.isLt) hcap _).2

/-- Hypothesis 3 (`hPriorLen`): TRUE under `Budgeted b` and `hReads`, even with `x.pubBytes`
prepended when call `owner` is reached and allowed (because `x.pubBytes` is the very first
read of `simulateP.code` in `simJournal`). -/
theorem rpl_hPriorLen
    (Env : EnvRpl pivot g base words layout tower ext terminal queryPoint foldPoint)
    (C : CampRpl F) (D : Finset Bytes) (calls : Nat) (b : HonestCall.Budget) (S I : Nat)
    (rest : Rest pivot g base words layout tower ext terminal queryPoint foldPoint)
    (hBudget : ∀ (table : ↥D → State)
      (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint),
      let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real simRest
      Budgeted b (entries (simJournal RPL Env () C d0)))
    (hReads : ∀ (table : ↥D → State)
      (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint),
      let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
        D calls rest table real simRest
      readsFrom (entries (simJournal RPL Env () C d0)) simSide ≤ S ∧
      readsFrom (entries (simJournal RPL Env () C d0)) verOrigin ≤ I) :
    ∀ (owner : Fin calls) (table : ↥D → State)
      (real simRest : Fin calls → SRpl pivot g base words layout tower ext terminal queryPoint foldPoint),
      (rplPriorReadsOf pivot g base words layout tower ext terminal queryPoint foldPoint
        earlyGuard traceGuard guard4 domain allocateWeights allocateEvaluation serialize variant available
        family policy familyTyped familyValid allocation initial simInitial cost charges exposed
        Env C D calls rest owner table real simRest).length ≤ b.work + S + I + b.submissions * 1111 := by
  intro owner table real simRest
  let d0 := drawOfInd pivot g base words layout tower ext terminal queryPoint foldPoint
    D calls rest table real simRest
  have htot : readsFrom (entries (simJournal RPL Env () C d0)) (fun _ => true) ≤
      b.work + S + I + b.submissions * 1111 := by
    have h1 := readsFrom_all_le_split (entries (simJournal RPL Env () C d0))
    have h2 := Nat.add_le_add (Nat.add_le_add (hBudget table real simRest).1 (hReads table real simRest).1)
      (hReads table real simRest).2
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_add_right _ _))
  unfold rplPriorReadsOf
  dsimp only
  cases hres : (callPrefixRun RPL Env () C owner.val d0).result with
  | inl _ =>
    exact (callPrefixRun_reads_length_le_budget RPL Env () C b S I owner.val d0
      (hBudget table real simRest) (hReads table real simRest)).2.2.2
  | inr h =>
    cases hal : @decide ((RPL).base.allowed h.c h.r) ((RPL).base.allowedDecidable h.c h.r) with
    | false =>
      simp only [hal, Bool.false_eq_true, ↓reduceIte]
      exact (callPrefixRun_reads_length_le_budget RPL Env () C b S I owner.val d0
        (hBudget table real simRest) (hReads table real simRest)).2.2.2
    | true =>
      simp only [hal, ↓reduceIte, List.length_cons]
      have hJ := simJournal_at_call_allowed RPL Env () C owner.val d0 h hres hal
      let z := callPrefixRun RPL Env () C owner.val d0
      let x := (RPL).base.publicOf d0.family h.c h.r
      let zPre := (preTrace RPL owner.val h.c h.r x h.ss (d0.simSamplerCoins owner.val) (d0.simCodeCoins owner.val)).runFrom d0.oracle z.final
      have hraw_le : (callPrefixRawReads RPL Env () C owner.val d0).length ≤
          readsFrom (entries z.journal) (fun _ => true) :=
        rawReadAddrs_length_le_readsFrom d0.oracle _ OracleState.empty
      have hzPre_ge : 1 ≤ readsFrom (entries zPre.journal) (fun _ => true) := by
        have hread_pos : ∀ {R : Type} (H : Bytes → State) (o : Origin) (q : Bytes)
            (next : State → PTrace AspisRR.Public ManySpend.Request Wire Bytes State Unit R)
            (s : OracleState Bytes State),
            1 ≤ readsFrom (entries ((PTrace.read o q next).runFrom H s).journal) (fun _ => true) := by
          intro R H o q next s
          simp only [PTrace.runFrom, entries_inl, readsFrom, List.filter_cons, List.length_cons]
          exact Nat.succ_pos _
        have hmark : ∀ {R : Type} (e : Event AspisRR.Public ManySpend.Request Wire Unit)
            (T : PTrace AspisRR.Public ManySpend.Request Wire Bytes State Unit R),
            readsFrom (entries ((PTrace.mark e T).runFrom d0.oracle z.final).journal) (fun _ => true) =
            readsFrom (entries (T.runFrom d0.oracle z.final).journal) (fun _ => true) := by
          intro R e T
          simp [PTrace.runFrom, entries_inl, readsFrom, List.filter_cons]
        dsimp only [zPre, preTrace, plift, PTrace.bind]
        change 1 ≤ readsFrom (entries (
          (PTrace.mark (.samplerStarts owner.val)
            (PTrace.mark (.codeStarts owner.val)
              (PTrace.read (.simulator owner.val .code) x.pubBytes _))).runFrom d0.oracle z.final).journal) (fun _ => true)
        rw [hmark, hmark]
        exact hread_pos d0.oracle (.simulator owner.val .code) x.pubBytes _ z.final
      have hrf_append : ∀ (l1 l2 : Log (Public := AspisRR.Public) (Request := ManySpend.Request)
          (Publication := Wire) (Q := Bytes) (A := State) (Ctx := Unit)),
          readsFrom (l1 ++ l2) (fun _ => true) =
            readsFrom l1 (fun _ => true) + readsFrom l2 (fun _ => true) := by
        intro l1 l2; simp [readsFrom, List.filter_append, List.length_append]
      have hsum_le : readsFrom (entries z.journal) (fun _ => true) +
          readsFrom (entries zPre.journal) (fun _ => true) ≤
          readsFrom (entries (simJournal RPL Env () C d0)) (fun _ => true) := by
        dsimp only [z, zPre, x]
        rw [hJ]
        simp only [entries_append, hrf_append]
        omega
      change (callPrefixRawReads RPL Env () C owner.val d0).length + 1 ≤ _
      exact Nat.le_trans (Nat.add_le_add hraw_le hzPre_ge) (Nat.le_trans hsum_le htot)

end RplB4SeamB

end AspisRR.Seam3.Provider

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Provider.rpl_hCallsBelow
#print axioms AspisRR.Seam3.Provider.rpl_hCallsBelow

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Provider.rpl_hPatchLen
#print axioms AspisRR.Seam3.Provider.rpl_hPatchLen

set_option pp.maxSteps 20 in
#check @AspisRR.Seam3.Provider.rpl_hPriorLen
#print axioms AspisRR.Seam3.Provider.rpl_hPriorLen
